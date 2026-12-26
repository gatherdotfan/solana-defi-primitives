#!/usr/bin/env python3
"""Resolve locked LiteSVM fixtures and the live Token program; reject any unexpected bytes."""
import hashlib
import io
import json
from pathlib import Path
import subprocess
import shutil
import tarfile
import urllib.request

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

# The Token program that mainnet and devnet run (p-token 1.0.0, checked 2026-12-23).
# LiteSVM ships an older build, so this one comes from a published crate.
CRATE = 'mollusk-svm-programs-token-0.18.1'
name, digest = 'p-token-1.0.0.so', '8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697'
target = output / name
if not target.exists() or hashlib.sha256(target.read_bytes()).hexdigest() != digest:
    url = f'https://static.crates.io/crates/mollusk-svm-programs-token/{CRATE}.crate'
    request = urllib.request.Request(url, headers={'User-Agent': 'solo-loan-fixtures'})
    with urllib.request.urlopen(request, timeout=60) as response:
        crate = tarfile.open(fileobj=io.BytesIO(response.read()), mode='r:gz')
    data = crate.extractfile(f'{CRATE}/src/elf/token.so').read()
    actual = hashlib.sha256(data).hexdigest()
    if actual != digest:
        raise SystemExit(f'Fixture hash mismatch: {name}: {actual}')
    target.write_bytes(data)
print(f'{digest}  {target}')
