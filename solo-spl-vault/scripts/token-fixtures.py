#!/usr/bin/env python3
"""Resolve locked LiteSVM fixtures and reject any unexpected executable bytes."""
import hashlib
import json
from pathlib import Path
import subprocess
import shutil

metadata = json.loads(subprocess.check_output([
    'cargo', 'metadata', '--locked', '--format-version', '1',
    '--manifest-path', 'tests/Cargo.toml'
]))
package, = [p for p in metadata['packages'] if p['name'] == 'litesvm']
assert package['version'] == '0.18.4'
source = Path(package['manifest_path']).parent / 'src/programs/elf'
expected = {
    'spl_token-3.5.0.so': '7b44674b9704fa7640fbebfac68389f338b500b8c2bc29175c27ed66838b5a3c',
    'pinocchio_token_program.so': '53e587eee80c786bcfba1450397d92179a0f01def776d19fb4ddf690d64431cc',
    'spl_associated_token_account-1.1.1.so': '6804554e69fd3a58caa191dc4a58f4c67223d30ca28ab8987f39fc18d2f7374d',
}
output = Path('artifacts/token-fixtures')
output.mkdir(parents=True, exist_ok=True)
for name, digest in expected.items():
    fixture = source / name
    actual = hashlib.sha256(fixture.read_bytes()).hexdigest()
    if actual != digest:
        raise SystemExit(f'Fixture hash mismatch: {name}: {actual}')
    shutil.copyfile(fixture, output / name)
    print(f'{actual}  {output / name}')
