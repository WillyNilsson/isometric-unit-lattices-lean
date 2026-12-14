# Number-field counterexample: venue preparation

Prepared on 14 December 2026 for supervisor review. No external submission was made.

## Result and proposed first wave

The manuscript proves that two nonisomorphic totally real degree-12 number fields have isometric full log-unit lattices. The closed Lean target additionally proves equality of the actual Mathlib regulators and realizes the ambient isometry by an explicit rational matrix. A separate closed certificate proves that matrix has exact order three. This directly answers the general isometry conjecture after Corollary C in [Cruz, arXiv:2512.03432v2](https://arxiv.org/abs/2512.03432v2).

The Hexagon manuscript and source archive are prepared in the hexagon directory. The source archive contains only main.tex and compiles with pdfLaTeX. The author field names Willy Nilsson; the methodology section explicitly credits ChatGPT/Codex for mathematical research, computation, formalization, review and writing. No human expert proof verification is claimed.

Palomar is a separate, blocked preparation: the current Lean 4.34.1 is below the pinned policy minimum and 21 of the 24 substantive Lean files lack the module command. The source tree has no line-size problem. A dedicated, fully verified port and the official full workflow are needed. No speculative port was made.

## Source and prior publication

- Baseline: [19a75b2da0759f3f6d3324fb5dddc4cf44b0805b](https://github.com/WillyNilsson/isometric-unit-lattices-lean/tree/19a75b2da0759f3f6d3324fb5dddc4cf44b0805b).
- Current scientific manuscript source: 89eecfe1581616e975f68ff172aeda472eaa7bec, manuscript version 1.4.
- Strongest proof input edition: f1600f35d675316f24d9c144ffa4a9fc833d37e2, version 1.3.
- Published certXiv article: [certxiv:2612.00070v2](https://certxiv.org/abs/certxiv:2612.00070v2), observed TCB-0 on 14 December 2026, CC BY 4.0 manuscript license.
- Earlier certXiv v1 remains an immutable historical edition. The v2 observation and the earlier v1 replay are recorded separately.

All 31 proof/build inputs and all 24 Lean modules are byte-identical across those three commits. The historical root manuscript and PDF remain unchanged. Version 1.5 in this directory is a separate editorial draft. Its mathematical body, proofs and tables are unchanged; typography, author formatting, date, verification history and an unsupported bibliography section locator were edited.

## Files and validation

- hexagon/main.tex, main.pdf and source.zip are the manuscript deliverables.
- hexagon/build.py rebuilds the PDF using two pdfLaTeX passes without shell escape and creates the source-only archive.
- hexagon/submission-metadata.json and cover-note.md contain truthful form text and prior-article disclosure.
- claims.json and claim-audit.md map each claim to its exact formal or written support.
- provenance.json records the edition history, exact source and editorial changes.
- evidence records the fresh finite replay, preservation checks, re-examination of the archived axiom log, current venue observation and manuscript build.
- palomar-readiness.json and palomar-readiness.md identify the concrete remaining Palomar work.
- FILES.json is the file inventory for publishing this preparation. It excludes itself from its own hash list.

The new finite replay passed. Re-examination of the archived source-pinned log found exactly the 216 expected axiom reports, using only Classical.choice, Quot.sound and propext. This preparation did not run Lean or claim a new kernel verification. The existing source and verification receipts are preserved.

## Required before external intake

The human author's public ORCID is [0009-0001-8081-528X](https://orcid.org/0009-0001-8081-528X), verified by the supervisor on 14 December. The supervisor must complete the remaining required author contact and human-specific declarations in the live intake form, choose the final venue action, and record the actual submission receipt. No form, agreement or copyright transfer has been executed.

The current certXiv record already licenses the manuscript CC BY 4.0. This preparation does not grant a license to the proof repository; its historical README says no license is granted by that copy and no repository LICENSE file was found. That distinction remains material for a Palomar source deposit.
