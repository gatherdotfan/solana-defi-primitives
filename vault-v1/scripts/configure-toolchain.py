#!/usr/bin/env python3
"""Bind this checkout to the verified, external lean-svm source directory."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    checkout = args.checkout.expanduser().resolve()
    if not checkout.is_dir():
        parser.error("external SDK checkout does not exist")
    if checkout.is_relative_to(root.parent):
        parser.error("lean-svm must stay outside the project repository")
    env = dict(os.environ, LEAN_SVM_DIR=str(checkout))
    subprocess.run(["python3", str(root / "scripts/check-toolchain.py")],
                   cwd=root, env=env, check=True)
    lakefile = root / "lakefile.toml"
    source, count = re.subn(r'^path = .*$', lambda _: f"path = {json.dumps(str(checkout))}",
                            lakefile.read_text(), flags=re.MULTILINE)
    if count != 1:
        raise SystemExit("Expected exactly one external dependency path; no files changed")
    manifest_path = root / "toolchain/lean-svm.json"
    manifest = json.loads(manifest_path.read_text())
    manifest["checkout"] = str(checkout)
    lakefile.write_text(source)
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    subprocess.run(["lake", "update"], cwd=root, env=env, check=True)
    print(f"Configured verified external SDK: {checkout}")


if __name__ == "__main__":
    main()
