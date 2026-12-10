#!/usr/bin/env python3
"""Offline local axiom-footprint checker for lean/VerifyAxioms.lean (not part of CI TCB)."""
import re, subprocess, sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
lean_dir = Path(__file__).resolve().parent.parent / "lean"
proc = subprocess.run(["lake", "env", "lean", "VerifyAxioms.lean"], cwd=lean_dir, capture_output=True, text=True)
print(proc.stdout)
if proc.stderr:
    print(proc.stderr, file=sys.stderr)
if proc.returncode != 0:
    sys.exit(proc.returncode)

decls = 0
for m in re.finditer(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    proc.stdout,
    re.S,
):
    decls += 1
    if m.group(2) is not None:
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        bad = axs - ALLOWED
        if bad:
            print(f"FAIL: {m.group(1)} uses disallowed axioms: {sorted(bad)}", file=sys.stderr)
            sys.exit(1)
if decls != 12:
    print(f"FAIL: expected 12 audited declarations, found {decls}", file=sys.stderr)
    sys.exit(1)
print(f"OK: verified all {decls} declarations rely solely on {sorted(ALLOWED)}.")
