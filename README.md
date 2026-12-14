# Two nonisomorphic totally real fields with isometric log-unit lattices

## New Palomar source edition: migration under validation

This branch contains a separate Lean 4.35.0 source port with canonical Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. It adds the independent,
Mathlib-only [Challenge](IsometricUnitsChallenge.lean), its matching
[Solution](IsometricUnitsSolution.lean), and a pinned full Palomar mechanical
preflight. The compared declaration is the original closed counterexample
for the **entire** unit lattices. It does not substitute a finite-index
subgroup or add a circular mathematical hypothesis.

The new source edition is licensed **CC BY 4.0**, with the complete legal
text in [LICENSE](LICENSE). This is a new grant for this source snapshot;
the earlier repository copies stated no source-license grant. Their
historical receipts and immutable Git commits remain unchanged. The prior
manuscript license and source-license history are distinct.

Read [the port record](publication/palomar-port/README.md) for reproduction,
the original edition, attribution and the current verification boundary.
Until an exact-commit run passes, the new migration must not inherit the
historical kernel/certXiv status or be described as Palomar-verified.

## Historical version 1.4 and original verification

The remainder of this section describes the preserved Lean 4.34.1 edition,
not the new port's compilation status. Run its historical commands only
after checking out the cited historical commit; its original input hashes
and audit files deliberately remain unchanged in this new edition.

Version 1.4 · Willy Nilsson directed the project. ChatGPT/Codex did the mathematical work, computation, formalization in Lean with Mathlib, and writing. Version 1.2 added ChatGPT's independent certificate audit and exact rational matrix description. Version 1.3 formally proves the matrix formula, its order, its action on the full unit lattices, and equality of the actual regulators. Version 1.4 clarifies the embedding calculation, citation context and verification provenance; all 31 proof/build inputs are unchanged. The [public repository](https://github.com/WillyNilsson/isometric-unit-lattices-lean) preserves version 1.2 at commit `07e12d518418b195e3f5f6452f817813b0a46b71` and version 1.3 at `f1600f35d675316f24d9c144ffa4a9fc833d37e2`. No human expert proof verification is claimed.

**Recorded venue result:** [certxiv:2612.00070v1](https://certxiv.org/abs/certxiv:2612.00070v1) earned TCB-0 in Lean job `job-b9173f8a9251` at the exact version 1.3 commit above. The public receipt in [audit/v1.4/venue-v1-record.json](audit/v1.4/venue-v1-record.json) distinguishes this 24-module build/kernel run from the earlier finite-only TCB-2 job and from our local full `--fresh` replay. The recorded grade belongs to that checked commit. This prose revision preserves its proof inputs; a new submission has its own venue replay status.

The conjecture is due to [José Cruz](https://arxiv.org/abs/2512.03432v2), page 3 after Corollary C. The counterexample concerns two non-Galois fields of degree 12. His separate Theorem D assumes the weak Schanuel conjecture and treats real Galois fields of degree greater than three. The manuscript states that distinction explicitly. See [the manuscript](paper.pdf) for Bosma and de Smit's degree-twelve arithmetic-equivalence context and de Smit's unit-index method. The formal proof does not import a transcendence theorem.

## The exact target

Read [IsometryTarget.lean](IsometryTarget.lean). The declaration `degree_twelve_counterexample` has no hypotheses. It produces two totally real number fields of degree 12, excludes every ring equivalence, and produces a real linear isometric equivalence carrying the entire log-unit lattice of one onto the other. The indexing sets include every complex embedding. All the embeddings in these fields are real. The logarithm of the norm of the image of a unit is the logarithm of its absolute value.

The original target states existence, and its proof uses the two radical towers in the paper. [ExplicitTarget.lean](ExplicitTarget.lean) is the default target in version 1.3. Its closed declaration `degree_twelve_matrix_certificate` proves the exact rational matrix identities, including exact order three. Its closed declaration `degree_twelve_explicit_counterexample` adds the full embedding-coordinate formula and `NumberField.Units.regulator K = NumberField.Units.regulator L` for the actual constructed fields. Neither declaration has mathematical hypotheses. The order-three assertion concerns the matrix on the common coordinate space; the isometry between the differently indexed embedding spaces has that matrix in the specified coordinates.

The model-level theorem `Twin.Explicit.model_regulators` derives regulator equality from the proved full-unit transport. The general theorem in `Twin/RegulatorInvariant.lean` preserves the augmented logarithmic determinant, then uses Mathlib's subgroup-index formula on fundamental families transported in both directions. No regulator-equality or arithmetic-equivalence assumption enters the closed theorem.

No minimum-degree, infinite-family, or exhaustive novelty claim is made. Dedekind zeta function and class-number equality remain written results and are not conclusions of the Lean targets.

## Reproduce the result

On a Linux host use Bash, Git, Python 3.12 without optimization, GNU coreutils and [elan](https://github.com/leanprover/elan). Use an empty build directory in a fresh copy. The first run downloads the public Lean toolchain and pinned packages and uses the public Mathlib cache. It needs substantially more space than the source archive. The fresh check can run quietly for a long time.

```sh
sha256sum -c Inputs.sha256
python3 -I -S -B verify_submission.py
bash replay.sh
```

The Python checks need only the standard library. The portable entry point checks the submitted file hashes, then runs the original source audit, arithmetic verifier and three-representation transcription check, including their negative controls. It also runs an independently implemented arithmetic check, computes the two odd integer determinants, and verifies the manuscript's exact rational isometry formula, its order three and all twelve character-basis transfers. Those checks complement the separate formal replay. The root `certxiv.json` explicitly selects the entry point; no Python dependencies are required.

The project pins Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. All eighteen original Lean modules remain byte-for-byte unchanged. Six additional modules bring the total to 24. The Lake project retains its initial package number 1.0.0. The paper is version 1.4. The harness checks the source hashes, direct imports, dependency revisions, default build and printed target. It asks for the axiom lists of 216 named theorems, rejects extra axioms and runs `lake env leanchecker --fresh -v ExplicitTarget`. The allowed set consists of `propext`, `Classical.choice` and `Quot.sound`. The source filter is a supplemental check for this project's syntax. The kernel checks the declarations. Use `bash replay.sh --cached` only if the matching dependencies and their compiled objects are already installed. No compiled Lean objects are distributed here. `CLAIMS.json` distinguishes the original counterexample, the formal matrix and regulator extension, and the written zeta/class-number results. A local replay receipt binds the exact proof inputs to a current run; certXiv's independent replay and classification are separate.

The completed version 1.3 local receipt is in [audit/v1.3/AUDIT.md](audit/v1.3/AUDIT.md): the full fresh replay passed in 637.367 seconds with unchanged proof inputs. The actual logs, per-file hashes, bounded AI source review and manuscript checks are included there. The version 1.4 record adds the subsequent venue result without changing any historical receipt. [REVIEW_RESPONSE.md](REVIEW_RESPONSE.md) explains the narrow prose changes and their checks.

To rebuild the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice with a standard TeX installation. TeX metadata can vary. The source and distributed PDF are both included in `SUBMISSION_SHA256SUMS`.

## Reading the construction

- `Twin/Base`, `Res`, `Local` and `Tower` treat the cubic, the two quadratic extensions, the local embeddings and the nonisomorphism certificate.
- `Twin/Data`, `Tables`, `Good`, `Witness`, `Characters` and `Sat` treat the units, residue characters, binary inverses and removal of the factor four.
- `Twin/Arch`, `Align`, `Log`, `Transfer`, `Fourth` and `Main` construct the Euclidean coordinate maps, transfer the products and assemble the theorem.

- `Twin/RationalMatrix`, `RealMatrix` and `Explicit` prove the finite matrix identities and identify the matrix with the full-unit-lattice matching.
- `Twin/RegulatorInvariant` and `Regulator` prove general regulator invariance and specialize it to the actual radical models.

The question and cited results belong to the authors credited in the paper. PARI/GP 2.17.2 helped find data. Its class-group algorithms and output are unnecessary for verification. The historical copies granted no source license; the new port's source snapshot is covered by the root CC BY 4.0 license, as explained above.
