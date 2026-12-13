# Degree-twelve isometric log-unit fields: version 1.3

Prepared on 13 December 2026 for the [public repository](https://github.com/WillyNilsson/isometric-unit-lattices-lean). The immutable version 1.2 baseline is commit `07e12d518418b195e3f5f6452f817813b0a46b71`. This revision preserves its eighteen Lean modules and adds six modules proving the exact matrix formula, the full-unit bridge and equality of the actual regulators.

## Submission files and replay

Use the matching `paper.pdf`, `paper.tex`, `references.bib`, root Lake project, `certxiv.json` and source manifests. The root Lean project builds `ExplicitTarget`. The root `certxiv.json` selects `verify_submission.py` explicitly and selects the root Lean project with `"lean": ["."]`. No Python packages are needed.

```sh
python3 -I -S -B verify_submission.py
bash replay.sh
```

The first command checks source digests and all original and independent finite certificates, including negative controls. The second uses Lean 4.34.1, the pinned Mathlib revision, the default build, the 216-declaration axiom audit and `leanchecker --fresh -v ExplicitTarget`. `--cached` is only for matching installed dependencies and compiled objects. Current replay receipts are separate from the historical version 1.2 evidence and bind all proof/build inputs by SHA-256.

## Completed local evidence

`audit/v1.3/formal-replay.json` and its log record the successful 637.367-second full fresh replay, all 216 theorem axiom reports and unchanged proof/build hashes. `audit/v1.3/AUDIT.md` explains the scope and limitations. The portable finite verifier also passed on the completed source package. These current receipts are not the historical v1.2 run and do not claim a certXiv result.

## Exact formal scope

`degree_twelve_counterexample` is unchanged. The new `degree_twelve_matrix_certificate` proves the exact rational matrix identities. The new `degree_twelve_explicit_counterexample` is a closed existential theorem producing two totally real degree-twelve fields with no ring equivalence, all their embeddings in the stated coordinate order, a real linear ambient isometry of their full log-unit lattices, its exact real matrix, and equality of their `NumberField.Units.regulator` values.

The displayed radical construction occurs in the proof. The model-level theorem `Twin.Explicit.model_regulators` proves regulator equality for every realization of those radical models. The general regulator theorem requires full-unit logarithmic transport and derives equality from determinants and subgroup indices; those transport hypotheses are proved for the actual models before the closed target is assembled.

Dedekind zeta function and class-number equality have written proofs and are not formal conclusions of this artifact. No minimum-degree, infinite-family, exhaustive novelty or human-review claim is made. `CLAIMS.json` records every distinction.

## Citation identity

The OpenAI item is identified by its exact title and the pinned GitHub source for the December 2026 release, as printed in the bibliography and `references.bib`. The preview's automated title-search match to a different 2015 publication was rejected; no DOI from that match is attached to this work. PARI/GP is cited at the sentence describing its role as a search aid. Its output is unnecessary for the finite or Lean verification.

## Suggested publication fields

**Title:** Two nonisomorphic totally real fields with isometric log-unit lattices

**Author:** Willy Nilsson

**Affiliation:** Independent researcher

**Primary subject:** Mathematics, number theory

**Abstract:** Use the version 1.3 abstract in `paper.tex`.

**Plain-language summary:** These two number systems have different multiplication structures, yet the lengths and angles formed by logarithms of all their units agree exactly. Their regulators also agree. The example answers Cruz's conjecture about whether this geometry determines a totally real number field.

**Tools and contribution:** Willy Nilsson directed the project. ChatGPT/Codex did the mathematical research, computation, Lean formalization and writing, including the independent certificate audit and this formal extension. Lean and Mathlib check the formal statements. No human expert proof verification or external review is claimed.

The local replay receipt and certXiv's independent replay are distinct. Venue status or a verification tier should be stated only after observing the venue's own result. The public repository URL above is the submission source; the publishing step should bind the submission to the actual new commit.
