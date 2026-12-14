"""Check this new port without rewriting or reinterpreting historical receipts."""
from __future__ import annotations

import hashlib
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
OUT = ROOT / "build/palomar-port"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
THEOREM = "IsometricUnits.degree_twelve_counterexample"


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit("FAIL: " + message)


def digest(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def imports(text: str) -> list[str]:
    return re.findall(r"(?m)^(?:public\s+)?import\s+([^\s/]+)", text)


def without_comments(text: str) -> str:
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    require(depth == 0, "unterminated block comment")
    return "".join(out)


def normalize_visibility(text: str) -> str:
    text = re.sub(r"(?m)^module\s*$", "", text)
    text = re.sub(r"(?m)^public import ", "import ", text)
    text = text.replace("@[expose] public noncomputable section", "noncomputable section")
    text = text.replace("@[expose] public section", "")
    return "\n".join(line for line in text.splitlines() if line.strip()) + "\n"


def statement(text: str) -> str:
    result = re.search(r"theorem degree_twelve_counterexample\s*:(.*?)\s*:=", text, re.S)
    require(result is not None, "central theorem declaration not found")
    return re.sub(r"\s+", " ", result[1]).strip()


def source_files() -> list[pathlib.Path]:
    return sorted(ROOT.glob("*.lean")) + sorted((ROOT / "Twin").glob("*.lean"))


def roots() -> list[str]:
    return sorted({m for p in source_files() for m in imports(p.read_text()) if m.startswith("Mathlib.")})


def structure() -> dict:
    baseline = json.loads((ROOT / "publication/palomar-port/source-baseline.json").read_text())
    expected = set(baseline["files"]) | {"IsometricUnitsChallenge.lean", "IsometricUnitsSolution.lean"}
    actual = {str(p.relative_to(ROOT)) for p in source_files()}
    require(actual == expected, "unexpected/missing authored Lean source")
    require((ROOT / "lean-toolchain").read_text().strip() == TOOLCHAIN, "toolchain")
    require(not (ROOT / "lakefile.lean").exists(), "multiple Lake configurations")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    require(next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib") == MATHLIB, "Mathlib pin")
    for p in manifest["packages"]:
        require(re.fullmatch(r"[0-9a-f]{40}", p["rev"]) is not None, "unpinned dependency " + p["name"])
        require(re.fullmatch(r"https://github.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", p["url"]) is not None, "dependency URL")
    banned = re.compile(r"\b(sorry|axiom|admit|native_decide|unsafe|extern|implemented_by|run_cmd|initialize)\b|#eval\b")
    for p in source_files():
        text = p.read_text()
        require(not p.is_symlink(), "Lean source symlink")
        require(re.match(r"\s*module\b", without_comments(text)) is not None, "missing module header: " + str(p))
        require(len(text.splitlines()) <= 10000, "oversized Lean source: " + str(p))
        if p.name != "IsometricUnitsChallenge.lean":
            require(not banned.search(without_comments(text)), "proof escape token: " + str(p))
    visibility_only = []
    for name, old in baseline["files"].items():
        new = normalize_visibility((ROOT / name).read_text())
        require(digest(new) == old["visibility_normalized_sha256"], "undocumented substantive port change: " + name)
        visibility_only.append(name)
    challenge = (ROOT / "IsometricUnitsChallenge.lean").read_text()
    solution = (ROOT / "IsometricUnitsSolution.lean").read_text()
    original = (ROOT / "IsometryTarget.lean").read_text()
    require(len(challenge.encode()) <= 100 * 1024 and len(challenge.splitlines()) <= 1000, "Challenge size")
    require(all(i.startswith("Mathlib.") for i in imports(challenge)), "project import in Challenge")
    require(statement(challenge) == statement(solution) == statement(original), "central statement changed")
    require("IsometricUnitsChallenge" not in imports(solution), "circular Solution import")
    config = json.loads((ROOT / "comparator.json").read_text())
    require(config == {
        "challenge_module": "IsometricUnitsChallenge", "solution_module": "IsometricUnitsSolution",
        "theorem_names": [THEOREM], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }, "unexpected Comparator configuration")
    result = {
        "result": "passed", "toolchain": TOOLCHAIN, "mathlib": MATHLIB,
        "authored_lean_files": len(actual), "historical_files_preserved_modulo_visibility": visibility_only,
        "central_statement_sha256": digest(statement(challenge)),
        "challenge_lines": len(challenge.splitlines()), "challenge_bytes": len(challenge.encode()),
        "challenge_imports": imports(challenge), "mathlib_roots": roots(),
        "scope": "structural, textual statement, and migration-preservation checks; not compilation or Comparator",
    }
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "structure.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def audit() -> dict:
    structure()
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for p in manifest["packages"]:
        path = ROOT / ".lake/packages" / p["name"]
        git = lambda *args: subprocess.check_output(["git", *args], cwd=path, text=True).strip()
        require(git("rev-parse", "HEAD") == p["rev"], "dependency HEAD: " + p["name"])
        require(not git("status", "--porcelain", "--untracked-files=no"), "modified dependency: " + p["name"])
    require((ROOT / ".lake/packages/mathlib/lean-toolchain").read_text().strip() == TOOLCHAIN, "canonical Mathlib toolchain mismatch")
    names = (ROOT / "theorems.list").read_text().splitlines() + [THEOREM]
    require(len(names) == len(set(names)) == 217, "theorem audit inventory")
    source = "module\nimport ExplicitTarget\nimport IsometricUnitsSolution\n" + "\n".join("#print axioms " + name for name in names) + "\n"
    run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=source, text=True, capture_output=True)
    raw = run.stdout + run.stderr
    (OUT / "axioms.log").write_text(raw)
    require(run.returncode == 0, "Lean axiom command failed; see build/palomar-port/axioms.log")
    found = {}
    for m in re.finditer(r"'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", raw):
        require(m[1] not in found, "duplicate axiom report")
        axioms = {a.strip() for a in (m[2] or "").split(",") if a.strip()}
        require(axioms <= ALLOWED, "unpermitted axiom in " + m[1])
        found[m[1]] = sorted(axioms)
    require(set(found) == set(names), "missing or unexpected axiom reports")
    result = {"result": "passed", "theorem_count": len(found), "axioms": found, "log_sha256": digest(raw)}
    (OUT / "axioms.json").write_text(json.dumps(result, indent=2) + "\n")
    return {"result": "passed", "theorem_count": len(found), "log_sha256": digest(raw)}


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "structure"
    if mode == "mathlib-roots":
        print("\n".join(roots()))
    elif mode == "structure":
        result = structure()
        print(json.dumps({k: v for k, v in result.items() if k not in {"mathlib_roots", "historical_files_preserved_modulo_visibility"}}, indent=2))
    elif mode == "audit":
        print(json.dumps(audit(), indent=2))
    else:
        raise SystemExit("usage: verify_palomar_port.py structure|mathlib-roots|audit")
