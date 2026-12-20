#!/usr/bin/env python3
"""Prepare an intentionally incorrect audit-only program, never overwrite production."""
from pathlib import Path
import shutil
base = Path(__file__).resolve().parents[1]
destination = base / "artifacts/audit-mutant"
(destination / "src").mkdir(parents=True, exist_ok=True)
for name in ("Cargo.toml", "Cargo.lock"):
    shutil.copyfile(base / "program" / name, destination / name)
source = (base / "program/src/lib.rs").read_text()
original = "Ok((after, r.checked_add(amount).ok_or(Error::Overflow)?))"
replacement = """// Deliberately wrong: original admission checks, half-sized transfer.
    let full_recipient = r.checked_add(amount).ok_or(Error::Overflow)?;
    Ok((after + amount / 2, full_recipient - amount / 2))"""
assert source.count(original) == 1, "Source changed; review mutation before applying"
(destination / "src/lib.rs").write_text(source.replace(original, replacement))
print(destination)
