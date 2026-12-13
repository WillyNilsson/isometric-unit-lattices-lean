# Degree-twelve isometric log-unit fields: submission preparation

Prepared on 13 December 2026. The revised manuscript is version 1.2 and adds exact determinant certificates and an explicit rational isometry of order three. The eighteen Lean source files remain the unchanged version 1.1 inputs. No external submission has been made by this audit.

## Files and replay

Use `paper.pdf`, its matching `paper.tex`, `references.bib`, and a public repository containing this directory. The version 1.1 baseline was compared with `WillyNilsson/paper-review` at commit `aec8694f601890141c55b430f49daa37ede489eb`: its manuscript and all 27 locally corresponding project files matched their Git blob hashes. The present revision changes the manuscript and supporting documentation while retaining the complete original Lean proof and its pins. This package is still a private preparation copy; the original copyright and publication decisions remain with its owner.

The root `certxiv.json` requests `verify_submission.py` explicitly. The same configuration explicitly selects the root Lean project with `"lean": ["."]`; its default target is `IsometryTarget`. No Python packages are required. The finite replay is read only and works under isolated Python:

```sh
python3 -I -S -B verify_submission.py
```

That command checks submission hashes, the original source audit, the arithmetic verifier, the manuscript/Python/Lean transcription comparison, and the added independent arithmetic and geometric checks. It does not claim that Python proves the number-field theorem.

The separate formal replay is:

```sh
bash replay.sh
```

It uses Lean 4.34.1, the pinned Mathlib dependency, the default build, the 176-declaration axiom audit, and `leanchecker --fresh -v IsometryTarget`. Fresh replay status is recorded outside this source package in the audit report, so historic logs cannot silently be treated as a new run.

## Exact verification scope

The declaration `degree_twelve_counterexample` states the complete existential counterexample. It has no mathematical hypotheses. It produces two totally real degree-twelve number fields with no ring equivalence, and a real linear isometric equivalence mapping the entire image of all algebraic-integer units of one field onto that of the other. The metric is ordinary Euclidean length on all complex embeddings; total reality identifies those coordinates with the manuscript's real embeddings.

The theorem does not formally assert the written zeta/regulator/class-number corollary, the additional rational-matrix and exact-order identities in Proposition 4, a minimal possible degree, an infinite family, or novelty. The displayed radicals are used in the proof's construction, while the public target states existence. `CLAIMS.json` lists these distinctions explicitly.

## What this audit adds

`independent_check.py` reads the manuscript data directly. Generic polynomial division rechecks the nine unit norm identities. Direct finite square sets reproduce the 22 character rows. A separate integer determinant algorithm gives determinants **5** and **−23** for the two printed binary matrices, so both reduce to invertible matrices over the two-element field. The geometric part constructs an exact rational 12-by-12 orthogonal map, independently expands and compares the manuscript formula, checks exact order three, checks its action on twelve basis vectors spanning all four character spaces, and checks the fourfold decomposition. `orthogonal_map.json` records that explicit map using an integer numerator and denominator four.

The existing verifier's 2,047 nonempty column products per field and the transcription check's three deliberate errors remain in the replay. The additional checks provide independently implemented evidence; they do not upgrade the formal scope by themselves.

## Suggested submission fields

**Title:** Two nonisomorphic totally real fields with isometric log-unit lattices

**Author:** Willy Nilsson

**Affiliation:** Independent researcher

**Primary subject:** Mathematics, number theory

**Abstract:** Use the abstract in `paper.tex`. It describes the complete counterexample and attributes the conjecture to Cruz. The wording about Lean should be accompanied by the actual successful replay of the pinned project.

**Plain-language summary:** These two number systems have different multiplication structures, yet the lengths and angles formed by the logarithms of all their units agree exactly. The example answers a specific conjecture about whether this geometry determines a totally real number field.

**Tools and contribution:** Willy Nilsson directed the project. ChatGPT/Codex did the mathematical research, computation, Lean formalization and writing. ChatGPT performed the additional audit and independently implemented exact checks. Lean and Mathlib check the formal statement. No human expert proof verification or external review is claimed.

**Tier to request after a successful formal replay:** TCB-0 for `degree_twelve_counterexample`. The Python checks and written corollary should retain their separate scope descriptions. The exact public repository commit, contact details, licence and any certXiv author confirmations belong to the final publication step and are not fabricated here.
