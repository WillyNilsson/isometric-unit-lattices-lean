#!/usr/bin/env python3
"""Build the editorial manuscript with pdfLaTeX and package only its TeX source.

This does not run Lean, execute a venue workflow, or submit the manuscript.
"""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE.parent / "evidence"
EVIDENCE.mkdir(exist_ok=True)
source = HERE / "main.tex"
started = datetime.now(timezone.utc).isoformat()
command = ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error", "main.tex"]
env = dict(os.environ)
env["SOURCE_DATE_EPOCH"] = "1797206400"
env["FORCE_SOURCE_DATE"] = "1"
# Optional local fallback for an installed TeX tree without generated formats/maps.
# Normal TeX Live installations need no override; the venue source archive is unchanged.
runtime = env.get("UNITS_TEX_RUNTIME")
if runtime:
    assert (Path(runtime) / "pdflatex.fmt").is_file()
    assert (Path(runtime) / "pdftex.map").is_file()
    env["TEXFORMATS"] = runtime + ":"
    env["TEXINPUTS"] = ".:/usr/share/texlive/texmf-dist/tex//:/usr/share/texmf/tex//:"
    for key, subdir in (("TFMFONTS", "tfm"), ("VFFONTS", "vf"),
                        ("T1FONTS", "type1"), ("ENCFONTS", "enc")):
        env[key] = f"/usr/share/texlive/texmf-dist/fonts/{subdir}//:/usr/share/texmf/fonts/{subdir}//:"
    env["TEXFONTMAPS"] = runtime + ":/usr/share/texlive/texmf-dist/fonts/map//:/usr/share/texmf/fonts/map//:"
passes = []
with tempfile.TemporaryDirectory(prefix="units-hexagon-pdf-") as temp:
    work = Path(temp)
    shutil.copyfile(source, work / "main.tex")
    for number in (1, 2):
        run = subprocess.run(command, cwd=work, env=env, text=True, capture_output=True)
        output = run.stdout + run.stderr
        (EVIDENCE / f"pdflatex-pass-{number}.log").write_text(output)
        passes.append({"pass": number, "return_code": run.returncode})
        if run.returncode:
            raise SystemExit(f"pdfLaTeX pass {number} failed; see evidence log")
    log = (work / "main.log").read_text()
    bad = [line for line in log.splitlines() if "Overfull" in line or "undefined" in line or "Rerun to get" in line]
    if bad:
        raise SystemExit("Unresolved manuscript build warnings: " + repr(bad))
    shutil.copyfile(work / "main.pdf", HERE / "main.pdf")
    (EVIDENCE / "pdflatex-final.log").write_text(log)

# The intake archive contains manuscript source only: no Lean or audit attachments.
with zipfile.ZipFile(HERE / "source.zip", "w", compression=zipfile.ZIP_DEFLATED) as archive:
    info = zipfile.ZipInfo("main.tex", (2026, 12, 14, 0, 0, 0))
    info.compress_type = zipfile.ZIP_DEFLATED
    info.external_attr = 0o644 << 16
    archive.writestr(info, source.read_bytes())
with zipfile.ZipFile(HERE / "source.zip") as archive:
    assert archive.namelist() == ["main.tex"]
    assert archive.read("main.tex") == source.read_bytes()

receipt = {
    "started_utc": started,
    "finished_utc": datetime.now(timezone.utc).isoformat(),
    "engine": subprocess.check_output(["pdflatex", "--version"], text=True).splitlines()[0],
    "command": command,
    "passes": passes,
    "shell_escape": False,
    "local_tex_format_map_override_used": bool(runtime),
    "external_figure_dependencies": False,
    "bibliography": "inline thebibliography; no BibTeX run or separate bibliography input",
    "unresolved_references_or_citations": False,
    "overfull_boxes": False,
    "archive_members": ["main.tex"],
    "file_sha256": {name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
                    for name in ("main.tex", "main.pdf", "source.zip")},
    "formal_proof_replayed": False,
    "submitted": False,
}
(EVIDENCE / "manuscript-build.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2))
