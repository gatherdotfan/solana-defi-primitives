"""Fail closed on reviewed source and selected-profile ELF identities."""
import hashlib
import json
import os
from pathlib import Path
import re
import struct

ROOT = Path(__file__).resolve().parent.parent
SOURCES = {'program/src/lib.rs', 'program/src/network.rs', 'program/Cargo.toml',
           'spec-lean/SoloLoan.lean', 'spec-lean/Reference.lean', 'profiles/devnet.json'}
BINARIES = {'program/target/deploy/solo_loan.so',
            'tests/cpi-caller/target/deploy/solo_loan_cpi_caller.so'}


def expected_files(pins, profile):
    if profile not in ('local', 'devnet'):
        raise ValueError('unknown build profile')
    if set(pins) != {'sources', 'local', 'devnet'}:
        raise ValueError('missing release profile')
    for key, required in [('sources', SOURCES), ('local', BINARIES), ('devnet', BINARIES)]:
        if set(pins[key]) != required:
            raise ValueError('incomplete hash manifest: ' + key)
        if any(not isinstance(value, str) or not re.fullmatch('[0-9a-f]{64}', value)
               for value in pins[key].values()):
            raise ValueError('invalid SHA-256: ' + key)
    return pins['sources'] | pins[profile]


def validate_architecture(data):
    if len(data) < 64 or data[:6] != b'\x7fELF\x02\x01' or struct.unpack_from('<I', data, 48)[0] != 3:
        raise ValueError('Loan deployment requires an ELF64 little-endian sBPF v3 artifact')


def main():
    profile = os.environ.get('LOAN_PROFILE', 'local')
    pins = json.loads((ROOT / 'profiles/release-hashes.json').read_text())
    validate_architecture((ROOT / 'program/target/deploy/solo_loan.so').read_bytes())
    for file, expected in expected_files(pins, profile).items():
        actual = hashlib.sha256((ROOT / file).read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f'reviewed hash mismatch: {profile}: {file}: {actual}')
        print(f'verified {profile}: {actual}  {file}')


if __name__ == '__main__':
    main()
