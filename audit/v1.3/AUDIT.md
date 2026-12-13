# Units v1.3: completed local verification

Date: 13 December 2026. Project direction: Willy Nilsson. Mathematical, formal and audit work: ChatGPT/Codex. This is AI-assisted verification with Lean's kernel, not independent human review.

## Result

The default `ExplicitTarget` build passed. The full harness then passed with **216 named theorem axiom reports**, the exact nine dependency revisions, the supplemental source/import filters and their negative controls, and `lake env leanchecker --fresh -v ExplicitTarget`. The fresh kernel replay checks the target together with its imports. The harness exited zero after **637.367 seconds** with **2,947,100 KiB** peak child-process resident memory. All **31 proof/build input hashes** were unchanged across that run. The receipt and actual output are `formal-replay.json` and `formal-replay.log`; no historical log was used as evidence for this result.

Lean is pinned to 4.34.1; Mathlib is pinned to `d13f23b723b8a846827a245b89c10fc7d3f11612`. The build used matching cached dependencies. The separate `--fresh` kernel gate replays the target and its imports; it is not a source rebuild of the entire Mathlib repository and not an independent implementation of Lean. All audited axiom sets are subsets of `propext`, `Classical.choice`, and `Quot.sound`.

## Mathematical scope

- `degree_twelve_matrix_certificate` proves the exact rational 12-by-12 matrix formula, orthogonality, preservation of the all-ones vector, integer-quarter entries and exact order three.
- `Twin.Explicit.matching_coordinates` identifies its real cast with the original ambient isometry on every vector. `matrix_maps_all_units` and `matrix_maps_log_lattices` use the established saturation proof to transport all actual units and the full log-unit lattices.
- `Twin.RegulatorInvariant.regulator_eq` derives equality of actual Mathlib regulators from two-way full-unit transport: it preserves an augmented logarithmic determinant and applies the positive subgroup-index formula to transported fundamental units. `Twin.Explicit.model_regulators` discharges those transport hypotheses for the radical models.
- `degree_twelve_explicit_counterexample` is a closed existential theorem. It supplies totally real, nonisomorphic degree-twelve fields, enumerations of all embeddings, the full ambient lattice isometry, its exact matrix formula, and `NumberField.Units.regulator K = NumberField.Units.regulator L`. None of those conclusions is supplied as a hypothesis.

The order-three assertion concerns the matrix in a common coordinate space; a field-to-field map with different source and target indexing spaces is identified with it by those enumerations. The displayed radical construction is in the proof, with model-level specializations available for inspection.

Zeta-function and class-number equality retain their **written-only** status. `ZETA_BOUNDARY.md` records the missing formal arithmetic-equivalence/Artin-factorization bridge. No such result is assumed in the closed regulator theorem. No minimum-degree, infinite-family, exhaustive novelty or human-review claim is made.

## Preservation, finite evidence and manuscript

All eighteen v1.2 Lean modules remain byte-for-byte unchanged. Six new modules add forty audited theorems. `baseline-v1.2.json` identifies the retained public commit `07e12d518418b195e3f5f6452f817813b0a46b71` and private prepared commit. The source-build receipt is separate from the final fresh replay receipt.

`AI_SOURCE_REVIEW.md` records a second agent's bounded semantic review of the regulator argument. `manuscript-check.json` binds the six-page PDF and its source and records the inspected pages. The original finite certificates, independent matrix calculation and mutation controls are exercised by the portable standard-library verifier; `finite-replay.json` records its actual run. Its receipt hashes mathematical/verifier inputs directly. The final package manifest additionally binds the audit receipts; `final-package-check.json` outside the package records the final complete-manifest check without a circular self-hash.

The OpenAI bibliography item retains its exact pinned GitHub identity; an automated title match to an unrelated 2015 DOI was rejected. PARI/GP is cited where its search-aid role is discussed. Its output is unnecessary for verification.

This is a completed **local** replay. Any certXiv tier or venue replay is a separate observed result and is not asserted here. Publication should overlay this checked delta on the immutable public baseline while retaining its historical audit evidence.
