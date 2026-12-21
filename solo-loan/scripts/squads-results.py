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
    for position, (row, expected) in enumerate(zip(rows, EXPECTED), 1):
        require(all(row.get(k) == v for k, v in expected.items()), f'row {position}: label/error/CPI')
        signature = row.get('signature')
        require(isinstance(signature, str) and signature and signature not in signatures, f'row {position}: signature')
        signatures.add(signature)
        status = row.get('status', {})
        require(status.get('confirmationStatus') in ('confirmed', 'finalized'), f'row {position}: confirmation')
        require('err' in status and status['err'] == expected['error'], f'row {position}: status error')
        require(type(status.get('slot')) is int and status['slot'] > 0 and status['slot'] == row.get('slot'), f'row {position}: slot')
        require(row.get('rollbackChecked') is (expected['error'] is not None), f'row {position}: rollback')
        require(type(row.get('bytes')) is int and 0 < row['bytes'] <= 1232, f'row {position}: packet size')
        require(type(row.get('units')) is int and 0 < row['units'] <= 600000 + position, f'row {position}: compute')
    return {'passed': True, 'profile': profile, 'transactions': 103, 'success': 97, 'rejections': 6}


if __name__ == '__main__':
    print(json.dumps(validate(json.loads(Path(sys.argv[1]).read_text()), sys.argv[2])))
