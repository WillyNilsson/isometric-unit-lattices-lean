# Degree-twelve isometric log-unit fields: version 1.4

Prepared on 13 December 2026 for the [public repository](https://github.com/WillyNilsson/isometric-unit-lattices-lean). The immutable version 1.3 baseline is commit `f1600f35d675316f24d9c144ffa4a9fc833d37e2`. This prose revision preserves all 24 Lean modules and all 31 proof/build inputs. It explains the arbitrary-relative-unit embedding calculation and the cited historical context. The formal matrix, full-unit bridge and actual regulator equality were added in version 1.3.

## Submission files and replay

Use the matching `paper.pdf`, `paper.tex`, `references.bib`, root Lake project, `certxiv.json` and source manifests. The root Lean project builds `ExplicitTarget`. The root `certxiv.json` selects `verify_submission.py` explicitly and selects the root Lean project with `"lean": ["."]`. No Python packages are needed.

```sh
python3 -I -S -B verify_submission.py
bash replay.sh
```

The first command checks source digests and all original and independent finite certificates, including negative controls. The second uses Lean 4.34.1, the pinned Mathlib revision, the default build, the 216-declaration axiom audit and `leanchecker --fresh -v ExplicitTarget`. `--cached` is only for matching installed dependencies and compiled objects. Current replay receipts are separate from the historical version 1.2 evidence and bind all proof/build inputs by SHA-256.

## Completed local evidence

`audit/v1.3/formal-replay.json` and its log record the successful 637.367-second full fresh replay, all 216 theorem axiom reports and unchanged proof/build hashes. `audit/v1.3/AUDIT.md` explains the scope and limitations. These historical receipts remain unchanged. Version 1.4 preserves every input to that run; its additional checks concern the revised manuscript, source hashes and portable finite verifier, not a new local Lean replay.

## Observed venue result

The public record for [certxiv:2612.00070v1](https://certxiv.org/abs/certxiv:2612.00070v1) reports TCB-0 at exact commit `f1600f35d675316f24d9c144ffa4a9fc833d37e2`, with declared TCB also TCB-0. Lean job `job-b9173f8a9251` built the root project and passed ordinary `leanchecker` calls covering its 24 modules. That log does not report `--fresh`. The earlier Python job `job-1f91b7f6ad10` earned TCB-2 for the finite check; it is not the final Lean result. The public receipt is retained in `audit/v1.4/venue-v1-record.json`.

The public review's discussion of missing venue replay and a TCB-2 declaration preceded this observed Lean result. Preserve the source commit with every status statement. A new prose submission has its own venue job; no old receipt is represented as a run on a new commit. No verification tier is used as a keyword in the suggested metadata below.

## Exact formal scope

`degree_twelve_counterexample` is unchanged. The new `degree_twelve_matrix_certificate` proves the exact rational matrix identities. The new `degree_twelve_explicit_counterexample` is a closed existential theorem producing two totally real degree-twelve fields with no ring equivalence, all their embeddings in the stated coordinate order, a real linear ambient isometry of their full log-unit lattices, its exact real matrix, and equality of their `NumberField.Units.regulator` values.

The displayed radical construction occurs in the proof. The model-level theorem `Twin.Explicit.model_regulators` proves regulator equality for every realization of those radical models. The general regulator theorem requires full-unit logarithmic transport and derives equality from determinants and subgroup indices; those transport hypotheses are proved for the actual models before the closed target is assembled.

Dedekind zeta function and class-number equality have written proofs and are not formal conclusions of this artifact. No minimum-degree, infinite-family, exhaustive novelty or human-review claim is made. `CLAIMS.json` records every distinction.

## Citation identity

The OpenAI item is identified by its exact title and the pinned GitHub source for the December 2026 release, as printed in the bibliography and `references.bib`. The automated title-search match to Seo's different 2015 publication was rejected; no DOI from that match is attached to this work. This revision confirmed the pinned GitHub file identity but could not read the PDF body through the available primary-source retrieval. Its inherited section-15 locator therefore remains unverified in this bounded citation check. It is motivation only, not a proof premise. `audit/v1.4/PRIMARY_SOURCE_CHECK.md` records exactly which primary passages were read. PARI/GP is cited at its search-aid sentence; the finite and formal checks do not require it.

## Suggested publication fields

**Title:** Two nonisomorphic totally real fields with isometric log-unit lattices

**Author:** Willy Nilsson

**Affiliation:** Independent researcher

**Primary subject:** Mathematics, number theory

**Abstract:** Use the abstract in `paper.tex`, unchanged from version 1.3.

**Plain-language summary:** These two number systems have different multiplication structures, yet the lengths and angles formed by logarithms of all their units agree exactly. Their regulators also agree. The example answers Cruz's conjecture about whether this geometry determines a totally real number field.

**Tools and contribution:** Willy Nilsson directed the project. ChatGPT/Codex did the mathematical research, computation, Lean formalization and writing, including the independent certificate audit, formal extension and this prose revision. Lean and Mathlib check the formal statements. Public AI review and the venue replay are recorded separately. No human expert proof verification is claimed.

The local full fresh replay and the observed venue replay are distinct. The publishing step should bind this revision to its actual new commit and retain the recorded v1 source/grade as historical evidence.
