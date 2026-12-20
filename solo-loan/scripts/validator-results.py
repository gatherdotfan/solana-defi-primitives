"""Validate the complete, ordered local-validator lifecycle transcript."""
import json
from pathlib import Path
import sys

# One-based transaction positions in the reviewed lifecycle (airdrops excluded).
EXPECTED_FAILURES = {10: 7, 17: 7, 24: 7, 29: 7, 36: 7,
                     13: 4, 20: 4, 27: 4, 32: 4, 45: 4, 38: 9, 40: 9}


def validate(text):
    lines = text.splitlines()
    if lines.count('PASS local validator') != 1:
        raise ValueError('missing or duplicate lifecycle completion')
    for label in ('loan', 'token', 'ata'):
        if lines.count('verified executable=' + label) != 1:
            raise ValueError('missing executable identity: ' + label)
    transactions = []
    for line in lines:
        if line.startswith('signature='):
            signature, status = line[len('signature='):].split(' status=', 1)
            transactions.append({'signature': json.loads(signature), 'status': json.loads(status)})
    if len(transactions) != 46:
        raise ValueError('expected exactly 46 lifecycle transactions')
    signatures = [tx['signature'] for tx in transactions]
    if not all(isinstance(sig, str) and sig for sig in signatures) or len(set(signatures)) != 46:
        raise ValueError('missing or duplicate signatures')
    for position, transaction in enumerate(transactions, 1):
        status = transaction['status']
        if status.get('confirmationStatus') not in ('confirmed', 'finalized'):
            raise ValueError(f'unconfirmed transaction {position}')
        code = EXPECTED_FAILURES.get(position)
        expected = None if code is None else {'InstructionError': [0, {'Custom': code}]}
        if 'err' not in status or status['err'] != expected:
            raise ValueError(f'unexpected outcome at transaction {position}: {status}')
    return {'passed': True, 'transactions': transactions}


if __name__ == '__main__':
    result = validate(Path(sys.argv[1]).read_text())
    if len(sys.argv) > 2:
        Path(sys.argv[2]).write_text(json.dumps(result, indent=2) + '\n')
    print('Verified 46 distinct confirmed outcomes: 34 successes, 12 exact rejections')
