# Two nonisomorphic totally real fields with isometric log-unit lattices

Version 1.2 · Willy Nilsson directed the project. ChatGPT/Codex did the mathematical work, computation, formalization in Lean with Mathlib, and writing. The revision adds ChatGPT's independent certificate audit and exact rational matrix description. No human proof verification or external assessment is claimed.

The conjecture is due to [José Cruz](https://arxiv.org/abs/2512.03432v2), page 3 after Corollary C. The counterexample concerns two non-Galois fields of degree 12. It is compatible with his Corollary C and his theorem for Galois fields. See [the manuscript](paper.pdf) for references, including Bosma and de Smit on arithmetic equivalence and de Smit on unit indices. The formal proof does not import a transcendence theorem.

## The exact target

Read [IsometryTarget.lean](IsometryTarget.lean). The declaration `degree_twelve_counterexample` has no hypotheses. It produces two totally real number fields of degree 12, excludes every ring equivalence, and produces a real linear isometric equivalence carrying the entire log-unit lattice of one onto the other. The indexing sets include every complex embedding. All the embeddings in these fields are real. The logarithm of the norm of the image of a unit is the logarithm of its absolute value.

The target states existence. The construction in its proof uses the two towers in the paper. It does not assert minimal degree, infinitely many examples, novelty, equality of zeta functions or equality of class numbers. The zeta, regulator and class number corollary has a separate written proof.

## Reproduce the result

On a Linux host use Bash, Git, Python 3.12 without optimization, GNU coreutils and [elan](https://github.com/leanprover/elan). Use an empty build directory in a fresh copy. The first run downloads the public Lean toolchain and pinned packages and uses the public Mathlib cache. It needs substantially more space than the source archive. The fresh check can run quietly for a long time.

```sh
sha256sum -c Inputs.sha256
python3 -I -S -B verify_submission.py
bash replay.sh
```

The Python checks need only the standard library. The portable entry point checks the submitted file hashes, then runs the original source audit, arithmetic verifier and three-representation transcription check, including their negative controls. It also runs an independently implemented arithmetic check, computes the two odd integer determinants, and verifies the manuscript's exact rational isometry formula, its order three and all twelve character-basis transfers. Those checks complement the separate formal replay. The root `certxiv.json` explicitly selects the entry point; no Python dependencies are required.

The project pins Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The proof sources total 1,877 lines across 18 modules and remain unchanged from version 1.1. The Lake project retains its initial package number 1.0.0. The paper is version 1.2. The harness checks the source hashes, direct imports, dependency revisions, default build and printed target. It asks for the axiom lists of 176 named theorems, rejects extra axioms and runs `lake env leanchecker --fresh -v IsometryTarget`. The allowed set consists of `propext`, `Classical.choice` and `Quot.sound`. The source filter is a supplemental check for this project's syntax. The kernel checks the declarations. Use `bash replay.sh --cached` only if the matching dependencies and their compiled objects are already installed. No compiled Lean objects are distributed here. `CLAIMS.json` distinguishes the main formal target, the written corollary and the additional matrix identities.

To rebuild the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice with a standard TeX installation. TeX metadata can vary. The source and distributed PDF are both included in `SUBMISSION_SHA256SUMS`.

## Reading the construction

- `Twin/Base`, `Res`, `Local` and `Tower` treat the cubic, the two quadratic extensions, the local embeddings and the nonisomorphism certificate.
- `Twin/Data`, `Tables`, `Good`, `Witness`, `Characters` and `Sat` treat the units, residue characters, binary inverses and removal of the factor four.
- `Twin/Arch`, `Align`, `Log`, `Transfer`, `Fourth` and `Main` construct the Euclidean coordinate maps, transfer the products and assemble the theorem.

The question and cited results belong to the authors credited in the paper. PARI/GP 2.17.2 helped find data. Its class-group algorithms and output are unnecessary for verification. No license is granted by this private copy.
