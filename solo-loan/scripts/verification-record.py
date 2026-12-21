"""Bind a successful run to profile, revision, source inputs and observed artifacts."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import uuid

ROOT = Path(__file__).resolve().parent.parent
EXCLUDED = {'artifacts', 'target', 'node_modules', '.lake', '__pycache__', '.git'}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def identity(root=ROOT):
    profile = os.environ.get('LOAN_PROFILE', 'local')
    if profile not in ('local', 'devnet'):
        raise ValueError('unsupported profile')
    revision = os.environ.get('SOURCE_REVISION')
    if (root.parent / '.git').exists():
        head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip()
        dirty = subprocess.check_output(['git', 'status', '--porcelain', '--untracked-files=all', '--', '.'], cwd=root, text=True)
        if dirty:
            raise ValueError('commit scoped source changes before release verification')
        if revision is not None and revision != head:
            raise ValueError('SOURCE_REVISION differs from checkout HEAD')
        revision = head
    if not revision or not re.fullmatch('[0-9a-f]{40}', revision):
        raise ValueError('clean exports require SOURCE_REVISION=<full archived commit>')
    files = {}
    for path in sorted(root.rglob('*')):
        relative = path.relative_to(root)
        if not any(part in EXCLUDED for part in relative.parts) and path.is_file():
            files[str(relative)] = [digest(path), bool(path.stat().st_mode & 0o111)]
    source_hash = hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()
    return {'profile': profile, 'revision': revision, 'sourceTreeSha256': source_hash}


def main():
    artifacts = ROOT / 'artifacts'
    current = identity()
    if sys.argv[1] == 'start':
        record = current | {'runId': str(uuid.uuid4()), 'startedAt': datetime.now(timezone.utc).isoformat()}
        (artifacts / 'verification-input.json').write_text(json.dumps(record, indent=2) + '\n')
    elif sys.argv[1] == 'finish':
        record = json.loads((artifacts / 'verification-input.json').read_text())
        if any(record.get(k) != v for k, v in current.items()):
            raise ValueError('verification inputs changed during run')
        binaries = json.loads((ROOT / 'profiles/release-hashes.json').read_text())[current['profile']]
        if any(digest(ROOT / path) != expected for path, expected in binaries.items()):
            raise ValueError('final binary mismatch')
        expected_marker = ''.join(f'{value}  {path}\n' for path, value in binaries.items())
        if (artifacts / 'candidate.sha256').read_text() != expected_marker:
            raise ValueError('candidate marker mismatch')
        evidence = ['squads-results.json', 'validator-results.json', 'candidate.sha256',
                    'spl_token-3.5.0.so.txt', 'pinocchio_token_program.so.txt', 'sbf-version.txt']
        record.update(status='passed', finishedAt=datetime.now(timezone.utc).isoformat(),
                      finalPass=f"PASS {current['profile']} verification", binaries=binaries,
                      evidence={name: digest(artifacts / name) for name in evidence})
        (artifacts / 'verified.sha256').write_text(expected_marker)
        (artifacts / 'verified.json').write_text(json.dumps(record, indent=2) + '\n')
    else:
        raise ValueError('expected start or finish')


if __name__ == '__main__':
    main()
