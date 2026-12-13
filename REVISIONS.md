# Revision history

## Version 1.2

Prepared on 13 December 2026 from version 1.1 at private repository commit `aec8694f601890141c55b430f49daa37ede489eb`.

### Mathematical additions

- The two character matrices have exact integer determinants `5` and `-23`. Their oddness is a short independent certificate of the full binary ranks.
- Proposition 4 writes the ambient isometry as `T = I_3 tensor A + S tensor B + S^2 tensor C`, proves its exact order three, orthogonality and preservation of the all-ones vector, and links it explicitly to the full-unit saturation argument.
- The independent checker rederives the unit identities and finite-field rows from the manuscript, expands the printed matrix formula independently of the earlier alignment construction, and tests every character-basis vector.

### Reproduction and scope

- All eighteen Lean source files, the target theorem and the original proof pins are unchanged.
- Added `certxiv.json`, `verify_submission.py`, a complete submission source manifest, `CLAIMS.json`, the explicit matrix JSON and an explanatory supplement.
- Added checked BibTeX metadata and publisher DOI links to the manuscript references.
- The formal target still certifies the complete existential counterexample. The written corollary and additional matrix/order identities retain their separately stated scope.
- Rebuilt and visually checked the version 1.2 PDF with Tectonic 0.17.0. The archive contains no compiled Lean dependencies.

### Manuscript identity

Baseline version 1.1 TeX SHA-256: `78653aa6fd923d07c7f30437fe050b2d8bf2456e2df19e08c0c8ffbf2a596105`.

Revised version 1.2 TeX SHA-256: `63f6deb15ea9a900dbf49d0a61aa3c79384d970617bdd411e2e07442aa5cf2e7`.

Revised version 1.2 PDF SHA-256: `cc07ac397debbc0e1236ec0c176adfc480c800d79316e4ce395c3d00449a83ce`.


## Version 1.3 — exact matrix and regulator formalization

- Preserve the eighteen original Lean source files byte-for-byte and retain their toolchain and dependency revisions.
- Add `Twin/RationalMatrix`, `Twin/RealMatrix` and `Twin/Explicit` to prove the printed rational formula, exact order three, and equality with the actual full-unit-lattice isometry.
- Add `Twin/RegulatorInvariant` and `Twin/Regulator` to prove regulator equality from augmented logarithmic determinants and the integral subgroup-index formula, specialized to the constructed fields.
- Add the closed `ExplicitTarget` and expand the axiom audit to 216 named theorems across 24 local modules.
- Explain the regulator argument in the manuscript and retain explicit written-only scope for Dedekind zeta function and class-number equality.
- Keep the public version 1.2 at commit `07e12d518418b195e3f5f6452f817813b0a46b71` as the immutable baseline. Current replay evidence is recorded separately from all earlier logs.

Version 1.3 TeX SHA-256: `ad9e0f3fd81d59c3574c5b4f71b1f12987d9fee1a6a16ebb70ff803422515e32`.

Version 1.3 PDF SHA-256: `e47f41c422b5f10bdc93c43c5424f58580130dbcd7004ddab678ed97a55bc320`.
