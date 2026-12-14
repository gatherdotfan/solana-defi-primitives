#!/usr/bin/env python3
"""Verify the exact external SDK base and reviewed local extension."""
from pathlib import Path
import hashlib
import json
import os
import subprocess

root = Path(__file__).resolve().parents[1]
manifest = json.loads((root / 'toolchain/lean-svm.json').read_text())
checkout = Path(os.environ.get('LEAN_SVM_DIR', manifest['checkout']))

def git(*args):
    return subprocess.check_output(['git', '-C', str(checkout), *args], text=True).strip()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

if git('rev-parse', 'HEAD') != manifest['base_revision']:
    raise SystemExit('lean-svm base revision mismatch')
if digest(root / 'toolchain/lean-svm-cursor.patch') != manifest['patch_sha256']:
    raise SystemExit('Recorded lean-svm patch hash mismatch')
# Every changed tracked or new source file must be part of the reviewed extension.
status = subprocess.check_output(
    ['git', '-C', str(checkout), 'status', '--porcelain', '--untracked-files=all'], text=True
).splitlines()
changed = {line[3:] for line in status}
if changed != set(manifest['files']):
    raise SystemExit(f'Unexpected lean-svm source changes: {sorted(changed)}')
for relative, expected in manifest['files'].items():
    if digest(checkout / relative) != expected:
        raise SystemExit(f'lean-svm patched file mismatch: {relative}')
print(checkout)
