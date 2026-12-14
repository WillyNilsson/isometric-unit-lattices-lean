# Number-field Palomar port

This is a new source edition under active compiler and mechanical validation.
It is a port of an existing result, not a new discovery or an assertion of
Palomar registration. The original verified sources and receipts remain in Git
history and in the existing historical audit directories.

## Exact source and scientific scope

- Starting repository head: `ad39df948305206ca9cd7bf2187e1293854faf50`.
- Original proof edition: `f1600f35d675316f24d9c144ffa4a9fc833d37e2`, Lean 4.34.1,
  canonical Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- New selected toolchain: Lean 4.35.0, official compiler commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- New canonical Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`; its own
  `lean-toolchain` is exactly `leanprover/lean4:v4.35.0`.
- Policy: `PalomarRegistry/PalomarPolicy` commit
  `948d98a183daabdf3936c9524d3900ebe896d790`.
- Full verification pipeline: `PalomarRegistry/PalomarSubmission` commit
  `e54accd4d2753bddebc7a485cad6f6ca73ec6df5`.

`IsometricUnitsChallenge.lean` states the complete hypothesis-free degree-twelve
counterexample using ordinary Mathlib fields, rings of integers, **all** units,
**all** complex embeddings and ambient real linear isometric equivalence.
Its direct imports are only canonical Mathlib. The Challenge does not import
`Twin`, a project statement alias, the Solution, or any other project source.

`IsometricUnitsSolution.lean` supplies exactly the same named declaration and
type using the genuine arithmetic construction. It does not import the
Challenge. The Challenge's deliberate proof hole is allowed for statement
comparison; the Solution and substantive proof closure must contain no such
hole. The compared theorem is `IsometricUnits.degree_twelve_counterexample`.

The existing exact-matrix and regulator modules are retained and compiled by
the additional source-check workflow, but their theorems are not among the
single entry's Comparator selections. The Challenge asserts no minimal degree,
infinite family, Dedekind zeta-function equality or class-number equality.

## What changed

The 21 legacy module files acquire `module`, public imports and explicit public
sections with exposed definitions. The three already modern module files keep
their existing syntax. The substantive theorem statements and proof bodies
are checked against `source-baseline.json` after removing only the specified
visibility syntax and blank lines. This preservation check is supplemental;
successful recompilation is still required.

The Lake toolchain, package and manifest are a new edition. The committed
manifest follows the exact official Mathlib manifest, with the direct Mathlib
requirement added and inherited dependencies marked accordingly. All dependency
revisions are full immutable SHAs. The source-check audit verifies the actual
checked-out revisions and Mathlib's exact toolchain before accepting axiom
reports.

The historical `Inputs.sha256`, `audit.py`, `replay.sh`, historical submission
metadata and historical audit receipts have not been rewritten. Those commands
are for their original checked-out edition and must not be used to claim that
this port has passed. Use the new commands below for this edition. The old
`certxiv.json` is likewise a historical entry point, not a new certXiv submission
package for this port.

## Reproduce the new checks

On a host with enough space for the pinned Lean release and imported Mathlib
cache, install the project toolchain through elan without changing unrelated
project defaults. Then run:

```bash
python3 tools/verify_palomar_port.py structure
mapfile -t roots < <(python3 tools/verify_palomar_port.py mathlib-roots)
lake exe cache get "${roots[@]}"
lake build IsometricUnitsChallenge IsometricUnitsSolution ExplicitTarget
python3 tools/verify_palomar_port.py audit
lake env leanchecker --fresh -v ExplicitTarget
```

The structure check binds all 24 original authored modules and requires the
independent Challenge, identical central statements, permitted module/import
structure and exact dependency pins. The new named-theorem audit includes all
216 historical exported theorem names plus the one new Solution declaration.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The explicit
fresh replay covers the full original substantive import closure; the complete
Palomar pipeline separately exports and verifies the selected Solution proof.

The full mechanical preflight is
`.github/workflows/palomar-port.yml`, job `full-palomar-preflight`. It calls
the exact pinned official reusable workflow with `mode: full`,
`execution_profile: palomar-standard-v1` and `comparator_config_path` explicitly
set. A successful local Lake build or a standalone Comparator is not a full
Palomar verdict. Palomar's mandatory independent-kernel and source/provenance
checks remain its responsibility. This workflow does not submit to the intake
server or consent to registration.

## License and attribution

The new snapshot grants CC BY 4.0 under the complete root `LICENSE`. That
decision is made under Willy Nilsson's standing publication authority; it is
not a claim that the earlier no-license source copies already licensed code.
Cited works and dependencies retain their own licenses. The original
manuscript's earlier CC BY 4.0 venue license is recorded separately from this
new source grant.

Willy Nilsson supplied research direction, coordination, resources and
publication authorization. ChatGPT/Codex performed the mathematics,
computation, proof formalization, writing and original source checks; ChatGPT
prepared this supervised migration. The venue's human-only author and
maintainer fields identify Willy's responsibility, not personal verification
of mathematics. No independent human expert review is claimed.

## Current validation boundary

The source structure and exact central statement preservation have passed
locally. Compilation, fresh replay, Comparator and the full independent-kernel
mechanical result must be established for the final commit. Follow the actual
logs and commit-bound workflow artifact; do not inherit an older edition's
grade. Supervisor review and external intake remain separate decisions.
