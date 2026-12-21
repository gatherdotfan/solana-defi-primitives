"""Independent ordered gate for real Squads evidence; never infer required rows from output."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
EXPECTED = json.loads((ROOT / 'scripts/squads-transactions.json').read_text())
SCENARIOS = [f'{role} principal={p} collateral={c}'
             for role in ('borrower', 'lender') for p in (0, 1) for c in (0, 1)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def base58_bytes(text, length):
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    require(isinstance(text, str) and length <= len(text) <= (88 if length == 64 else 44), 'base58 length')
    value = 0
    for char in text:
        require(char in alphabet, 'invalid base58')
        value = value * 58 + alphabet.index(char)
    raw = b'\0' * (len(text)-len(text.lstrip('1'))) + value.to_bytes((value.bit_length()+7)//8, 'big')
    require(len(raw) == length and any(raw), 'invalid decoded identity length or zero identity')
    return raw


def validate(report, profile):
    require(profile in ('local', 'devnet') and report.get('profile') == profile, 'profile mismatch')
    pins = json.loads((ROOT / 'profiles/release-hashes.json').read_text())
    require(report.get('programSha256') == pins[profile]['program/target/deploy/solo_loan.so'], 'ELF mismatch')
    require(report.get('squadsPin') == json.loads((ROOT / 'fixtures/squads-devnet.json').read_text()), 'fixture mismatch')
    require(report.get('completed') == SCENARIOS and report.get('scenarios') == 8, 'scenario coverage')
    require(report.get('custodyReceiptsChecked') == SCENARIOS, 'custody/receipt coverage')
    require((report.get('transactions'), report.get('success'), report.get('rejections')) == (103, 97, 6), 'totals')
    rows = report.get('evidence', [])
    require(len(EXPECTED) == len(rows) == 103, 'transaction count')
    signatures = set()
    previous_slot = 0
    members, multisigs, proposals = {}, {}, {}
    for position, (row, expected) in enumerate(zip(rows, EXPECTED), 1):
        require(isinstance(row, dict) and all(k in row and row[k] == v for k, v in expected.items()), f'row {position}: missing field or operation attribution')
        signature = row.get('signature')
        require(isinstance(signature, str) and signature and signature not in signatures, f'row {position}: signature')
        base58_bytes(signature, 64)
        signatures.add(signature)
        status = row.get('status', {})
        require(isinstance(status, dict), f'row {position}: malformed status')
        require(status.get('confirmationStatus') in ('confirmed', 'finalized'), f'row {position}: confirmation')
        require('err' in status and status['err'] == expected['error'], f'row {position}: status error')
        require(type(status.get('slot')) is int and status['slot'] > 0 and status['slot'] == row.get('slot'), f'row {position}: slot')
        require(row['slot'] >= previous_slot, f'row {position}: chronological slot order')
        previous_slot = row['slot']
        require(type(row['sequence']) is int and type(row['loanCpi']) is bool, 'invalid ordinal/CPI type')
        for field in ('approvalMember', 'approvalProposal', 'approvalMultisig', 'transactionSigners'):
            require(field in row, f'row {position}: missing {field}')
        signers = row['transactionSigners']
        require(isinstance(signers, list) and signers, 'missing observed signers')
        for signer in signers:
            base58_bytes(signer, 32)
        require(len(set(signers)) == len(signers), 'duplicate observed signers')
        role = row['approvalRole']
        if role is None:
            require(all(row[k] is None for k in ('approvalMember','approvalProposal','approvalMultisig')), 'unexpected approval')
        else:
            member, proposal, multisig = (row[k] for k in ('approvalMember','approvalProposal','approvalMultisig'))
            for key in (member, proposal, multisig):
                base58_bytes(key, 32)
            require(member in signers, 'approval voter not an observed signer')
            require(members.get(role, member) == member, 'approval voter changed')
            members[role] = member
            require(len(set(members.values())) == len(members), 'approval roles share a voter')
            vault = row['approvalVaultIndex']
            require(type(vault) is int and multisigs.get(vault, multisig) == multisig, 'multisig attribution changed')
            multisigs[vault] = multisig
            require(len(set(multisigs.values())) == len(multisigs), 'distinct test multisigs aliased')
            identity = (multisig, row['approvalIndex'])
            require(proposals.get(identity, proposal) == proposal, 'approval pair references different proposals')
            proposals[identity] = proposal
            require(len(set(proposals.values())) == len(proposals), 'different proposal identities aliased')
        require(row.get('rollbackChecked') is (expected['error'] is not None), f'row {position}: rollback')
        require(type(row.get('bytes')) is int and 0 < row['bytes'] <= 1232, f'row {position}: packet size')
        require(type(row.get('units')) is int and 0 < row['units'] <= 600000 + position, f'row {position}: compute')
    return {'passed': True, 'profile': profile, 'transactions': 103, 'success': 97, 'rejections': 6}


if __name__ == '__main__':
    print(json.dumps(validate(json.loads(Path(sys.argv[1]).read_text()), sys.argv[2])))
