"""Read-only, standard-library replay of this submission's finite evidence.

Works in isolated Python mode and from any initial working directory.
It does not build Lean or turn finite checks into proof of the main theorem.
"""
from pathlib import Path
import hashlib
import importlib.util
import os
import runpy
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
sys.dont_write_bytecode = True

if not __debug__:
    raise SystemExit("Run without -O: the archived verifiers use assertions.")

# Include manuscript, data, verifier and configuration integrity in the replay.
for line in (ROOT / "SUBMISSION_SHA256SUMS").read_text().splitlines():
    expected, name = line.split("  ", 1)
    path = (ROOT / name).resolve()
    if not path.is_relative_to(ROOT):
        raise SystemExit("Unsafe manifest path")
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit("Source digest mismatch: " + name)
print("PASS submission source digests")

runpy.run_path(str(ROOT / "audit.py"), run_name="__main__")
spec = importlib.util.spec_from_file_location("verify", ROOT / "verify.py")
verifier = importlib.util.module_from_spec(spec)
sys.modules["verify"] = verifier
spec.loader.exec_module(verifier)
verifier.verify()
runpy.run_path(str(ROOT / "compare.py"), run_name="__main__")
runpy.run_path(str(ROOT / "independent_check.py"), run_name="__main__")
print("PASS complete finite replay; Lean build and kernel replay are separate.")
