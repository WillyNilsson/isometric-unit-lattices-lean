# Response to the public review of certxiv:2612.00070v1

Manuscript version 1.4 is a prose revision of public source commit `f1600f35d675316f24d9c144ffa4a9fc833d37e2`. It preserves all 24 Lean modules and all 31 proof/build inputs. The main theorem, corollary, explicit-matrix proposition, printed certificates, verifier programs and `CLAIMS.json` are unchanged in mathematical scope.

## Arbitrary relative units and the shift convention

Proposition 4 now names the subfield isomorphism `φ_j` and states the equality of restricted embeddings

\[
 (\tau_{-,i,\alpha,\beta}|_{E_{-,j}})\circ\varphi_j
 =\tau_{+,i-2j,\alpha,\beta}|_{E_{+,j}}
 =\tau_{+,i+j,\alpha,\beta}|_{E_{+,j}}.
\]

The text checks this equality on both generators, `θ` and the relative radical. It therefore includes the action on the coefficients in `F` of every element `a + b s_{+,j}`. Passing to absolute logarithms gives the whole profile shift `S^j`; the relative norm condition puts the log vector in its indicated character space. Consequently the beta component uses `S` and the alpha-beta component uses `S²`. This explanation applies to all relative units, including relative norm `−1`, and uses the existing saturation argument to reach the entire unit lattice. It does not restrict the map to the nine displayed witnesses.

## Literature context

The context paragraph now gives precise locations and scope for the classical arithmetic-equivalence and unit-index background, then explains the additional integral-lattice task in this construction. It also distinguishes Cruz's general conjecture from his separate conditional Galois theorem. [The bounded primary-source record](audit/v1.4/PRIMARY_SOURCE_CHECK.md) identifies the passages actually read and the unresolved OpenAI PDF-body access. No unsupported novelty, minimum-degree or exhaustive-search claim is introduced.

The OpenAI bibliography entry retains the exact pinned GitHub identity. The unrelated automatic 2015 DOI match is not adopted. The reference supplies motivation only; its result is not a premise of any proof in this artifact.

## Verification provenance

The public review was created at `2026-12-13T20:54:44+00:00`. The subsequently observed public record reports the Lean job `job-b9173f8a9251` as verified, with its completion field `2026-12-13T21:00:40+00:00`, at the exact source commit above. It earned TCB-0. The earlier finite-check job `job-1f91b7f6ad10` earned TCB-2. The record's declared tier is now also TCB-0.

The public receipt in [audit/v1.4/venue-v1-record.json](audit/v1.4/venue-v1-record.json) includes the two job logs. The venue built and checked all 24 local modules with ordinary `leanchecker`. Our archived version 1.3 local run separately used `leanchecker --fresh -v ExplicitTarget` and audited 216 named declarations. Those records retain their original scope, timestamps and inputs; the older version 1.2 preparation evidence remains historical. This revision does not relabel an old receipt as a run on a new commit. The publishing step and any new venue replay have their own source identity.

## Checks for this prose revision

The revision record binds the manuscript and PDF to all 31 unchanged proof/build inputs, the unchanged finite-verification programs and the exact public baseline blobs. The manuscript is rebuilt and its changed pages inspected; the portable finite verifier checks the final source manifest and all existing exact certificates. The resulting evidence is recorded in `audit/v1.4/revision-check.json`. No new Lean run is needed to validate an unchanged proof graph, and none is claimed for this prose revision.
