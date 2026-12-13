# Independent preparation audit: isometric log-unit fields

**Verdict, 13 December 2026:** this is a strong submission candidate. I found no mathematical gap in the stated degree-twelve counterexample after reconstructing the argument, checking the precise conjecture, inspecting its closed Lean target and the decisive formal steps, and independently rerunning the exact finite certificate. The fresh Lean build, complete 176-declaration axiom audit and fresh kernel replay have now all passed on this exact preparation. The report does not count the package's historical logs as a new formal run.

The main theorem concerns two totally real, nonisomorphic number fields whose **entire** log-unit lattices are isometric. The finite certificates and formal target address precisely that distinction. This is substantially stronger evidence than agreement of approximate Gram matrices or selected short vectors.

## Snapshot and work completed

The manuscript was fetched at private repository commit `aec8694f601890141c55b430f49daa37ede489eb`, path `papers/Cruz/paper.tex`, Git blob `328d703920051bccf2816b703228f37711ad6636`. Its SHA-256 is `78653aa6fd923d07c7f30437fe050b2d8bf2456e2df19e08c0c8ffbf2a596105`. It is byte-for-byte identical to the manuscript in the retrieved version 1.1 package. The 27 locally corresponding files in `papers/Cruz/lean` also match their pinned Git blob hashes. This comparison included all eighteen Lean modules, the Lake pins, verifier and source-audit files.

I preserved the version 1.1 baseline and all original Lean proof inputs. The prepared directory `submission/` contains revised manuscript version 1.2, adding the two integer determinant certificates and a proposition describing the exact rational, order-three isometry. It also adds a single portable replay entry point, explicit certXiv configuration, independent exact checks, a claim ledger, checked BibTeX and publication metadata guidance. It contains no credentials, external submissions or invented public repository URL.

Freshly executed checks:

| Check | Result and scope |
|---|---|
| Existing `verify.py` | Passed. Nine relative norm identities; local degree/nonisomorphism witnesses; 22 character rows; 2,047 nonempty binary column combinations for each field. |
| Existing `compare.py` | Passed. Four local rows and 24 square flags; all nine unit coefficient pairs; 22 rows across manuscript, Python and Lean; both binary inverses; three deliberately corrupted entries rejected. |
| Existing `audit.py` | Passed source audit. Input hashes, eighteen reachable local modules, 28 direct Mathlib imports, and five prohibited-source negative controls. The complete formal replay also checked all nine pinned dependency repositories and the exact set of 176 local declarations. |
| New `independent_check.py` | Passed. Generic polynomial division, direct square sets, independent integer determinants, exact 12-by-12 orthogonal map, and all twelve character-space basis transfers. |
| New aggregate replay | Passed under Python 3.12.16 with `-I -S -B`, starting outside the project. An additional run used read-only files and a 512 MiB address-space limit; no file hashes changed. The source makes no network calls; that local run did not install a separate network namespace. |
| Fresh formal replay | Passed `bash replay.sh --cached` with Lean 4.34.1 and pinned Mathlib. All eighteen local modules rebuilt; all 176 audited declarations use only `propext`, `Classical.choice` and `Quot.sound`; the extra-axiom negative control was rejected; `leanchecker --fresh -v IsometryTarget` passed the target with all its imports; final source hashes passed. |
| PDF rebuild and inspection | Revised version 1.2 compiled with Tectonic 0.17.0: six pages, 101,043 bytes. No TeX warnings or overfull boxes. The changed certificate, explicit proposition/proof, verification scope and references were visually inspected. |

The configured finite replay finished in 0.0584 seconds under the stated 512 MiB limit. The complete formal replay took 724.786 seconds, including the source build, declaration audit and fresh kernel check; peak child resident memory was 3,364,744 KiB (about 3.21 GiB). Timing is local evidence, not a promise about certXiv's runner. [Formal replay output](formal-replay.log), [formal run metadata](formal-replay.json), [finite replay output](finite-replay.log) and [finite run metadata](finite-replay.json) are stored beside this report. Both fresh runs identify submission manifest `40328a592a9ea56ea7edc4a64e61c7532d7742c7e6700fb508c4027c4826c264`.

## Independent reconstruction of the argument

### 1. The fields and the local obstruction

Let `f(X)=X³+X²−2X−1`. Its only possible rational roots are ±1, and neither is a root. Sign changes on `(-2,-1)`, `(-1,0)` and `(1,2)` give its three real roots. The map `theta -> theta²−2` cycles them and has order three. Therefore the cubic field is cyclic and all factors `(3+theta_i)(4+theta_i)` are positive.

The two quadratic adjunctions have the intended degrees. At the listed root modulo 43, `3a0` is a nonzero nonsquare; an alleged square in the cubic field would map to a square in the corresponding 43-adic field, contradicting its reduction. At 71 the first radical lifts but the second radical on either side remains nonsquare. Thus both towers have degree `3*2*2=12`. Every conjugate radicand is positive, giving twelve distinct real embeddings.

An arbitrary field isomorphism need not fix the displayed cubic generator, so testing only an isomorphism over the common cubic would be insufficient. The manuscript avoids that error: its value at the generator must be one of the three roots, all already in the target cubic. The 97-adic witness excludes the two nonidentity choices, and the 113-adic witness excludes the remaining choice. I checked this chain against `Twin.noniso`, which accepts an arbitrary ring homomorphism, not an `F`-linear homomorphism. The closure of the local implications is genuine.

### 2. Units with denominator two are integral

The nine displayed elements have the form `(A+C*s)/2`. Their coefficients need not all be even. That does not create an integrality gap: the exact identity `A²−d*a*C²=4n`, with `n=±1`, gives the monic equation `Y²−A*Y+n=0`. Both the element and its inverse are integral. The two negative-norm units belong to the relative kernel after quotienting by the global signs. Omitting them or treating relative norm −1 as invalid would change the argument.

The fresh independent implementation uses ordinary polynomial convolution followed by division by the monic cubic, rather than the archived verifier's closed triple-multiplication formula. All nine identities agree.

### 3. Why the proof reaches the full lattice

Write `U=O_K^×/{±1}` and let `H` be the sum of the base unit group and the three relative kernels. Distinct Klein-group characters make the summands orthogonal. Their group-ring character sum gives `4U⊂H`. This bounds the possible missing quotient by exponent four; it does not yet show that the quotient vanishes.

The residue characters are defined on **every** global unit: each chosen local embedding maps an algebraic integer to a p-adic integer, and a global unit has nonzero reduction. The primes are congruent to one modulo four, so the characters kill the global minus sign, as well as every square. They therefore descend to `U/2U`. This is what makes the finite matrix certificate a saturation test rather than a test merely inside a displayed sublattice.

Dirichlet's theorem gives rank eleven. The two character matrices have full rank eleven modulo two. Hence `U=H+2U`; substituting the same equality once more yields `U=H+4U=H`. The additional integer determinant calculation gives determinants `5` and `−23`, independently confirming full binary rank. These are determinants of the **character matrices**, not regulators or fundamental-unit indices.

The formal implementation uses the same logic without assuming a fundamental-unit basis was computed. `Twin.saturation` derives the conclusion from rank eleven, dual signals killing signs and squares, group closure, coverage of fourth powers, and coverage of the eleven witnesses. `Twin.Res.signals` constructs the signals from the actual local data. `Twin.Model.all_units` applies the result to all units, not a finite list.

### 4. Why separately matching quadratic fields is sufficient

The three quadratic subfields are paired by different cyclic automorphisms of the cubic field. Those maps need not glue to a field isomorphism of the degree-twelve towers; the local obstruction proves that they cannot. The lattice comparison only needs their restrictions to the orthogonal relative-unit components. An inner product computed in the base field is multiplied by four in either tower, and one computed in a quadratic subfield by two. Thus the component maps preserve the required metrics. Integral saturation then turns the componentwise comparison into an isometry of the entire lattice.

Proposition 4 of the revised paper and the new supplement make this map explicit. In four-character coordinates it fixes two components and cycles the three cubic places in opposite directions on the other two. Conjugating back by the normalized four-by-four Hadamard matrix gives a rational matrix with denominator four. I checked its exact orthogonality and its action on twelve basis vectors spanning all four character components. It has order three and fixes the all-ones vector. These extra identities are exact finite evidence; the main general lattice map is already formalized in `Twin.Model.matching` and `Twin.Model.maps_onto`.

## What the formal statement does and does not establish

`IsometryTarget.lean` exposes `degree_twelve_counterexample` with no hypotheses. Its existential output consists of two fields and their number-field structures, total reality, degree twelve, absence of a ring equivalence, and a real linear isometric equivalence sending the range of the logarithm map on **all units** exactly onto the other range. The target uses ordinary Mathlib definitions rather than a project-defined predicate that might silently weaken the claim. Complex embeddings index the ambient space, and total reality makes them exactly the real embeddings needed by the manuscript.

The radical models occur inside the proof. The public target is existential, so it should be described as a formal proof of the existence of the stated counterexample, with a transparent construction, rather than as a target explicitly naming `2*cos(2*pi/7)`.

The equality of zeta functions, regulators and class numbers is a written corollary. I reconstructed its proof: the Klein-character relation yields the zeta product identity including ramified factors; each quadratic subfield is paired with an isomorphic one; isometry gives equal regulator covolumes; arithmetic equivalence gives equal discriminants; the analytic class-number formula then gives equal class numbers. The proof is credible, but the closed Lean target does not assert these facts. `CLAIMS.json` retains that boundary. No minimal-degree, infinite-family or priority theorem is claimed.

## Conjecture, literature and citation check

I opened the primary [Cruz version 2 PDF](https://arxiv.org/pdf/2512.03432v2). Printed page 3, after Corollary C, explicitly conjectures the general totally-real implication. Definition 3.3 uses equality of Gram matrices in some lattice bases, which follows from the ambient lattice isometry here. His separate theorem for real Galois fields has additional hypotheses. The example's non-Galois status therefore matters and is already correctly stated in the manuscript. This is a match to a specific conjecture, not a refutation of his conditional Galois theorem.

I checked [Bosma and de Smit's original paper](https://www.math.ru.nl/~bosma/pubs/ANTS2002.pdf), including its degree-twelve landscape and Theorem 3, and [the publisher's record](https://link.springer.com/chapter/10.1007/3-540-45455-1_6). The cited DOI is `10.1007/3-540-45455-1_6`. The [Acta Arithmetica record](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/98/2/83708/brauer-8211-kuroda-relations-for-s-class-numbers) and original PDF verify de Smit's title, pages and DOI `10.4064/aa98-2-3`; its discussion supports the established Brauer/Kuroda and unit-index background. The OpenAI reference resolves at the pinned public commit and is described as motivation only. The official PARI archive has the cited version 2.17.2; PARI is not required for replay.

Targeted searches for isometric log-unit lattices, degree-twelve examples and counterexamples surfaced the original conjecture and related arithmetic-equivalence literature, but no matching earlier example. This is a limited search result, not a guarantee of priority. The manuscript already acknowledges the established arithmetic-equivalence and unit-index methods. Its proposed contribution is the exact full-lattice counterexample and certificate, not the general existence of arithmetically equivalent fields.

## Concrete submission improvements and completion

The old default Python discovery would run `verify.py` but omit the manuscript/Lean transcription comparison. `compare.py` also imports `verify` in the ordinary way and does not run directly under Python's isolated `-I` mode. The added `verify_submission.py` makes its module loading explicit and executes all finite checks from any initial working directory. A fresh manifest includes the manuscript, verification scripts and replay configuration, so the finite replay is tied to the exact submitted text and data. `certxiv.json` explicitly selects that entry point and the root Lean project.

The fresh Lean 4.34.1 build and kernel replay are complete. The original `replay.sh` passed without modifying any proof source or weakening any check. The new log explicitly reports a fresh kernel replay of the target with all its imports. No correction of the original counterexample theorem was needed. Version 1.2 adds the independently established explicit matrix formula and its order, while the Lean project remains byte-identical to the reviewed version 1.1 proof inputs. The prepared source archive is `isometric-units-v1.2-submission.zip`, SHA-256 `6cca185c7d117e571579708a131cb4b75d18ec658d5442b5d1223b879b373f0b`. It includes the rebuilt PDF/TeX, bibliography, exact claim map, Lean project, finite certificates and explicit certXiv configuration, and excludes downloaded dependencies.

The public hosting, exact public commit, author-facing confirmations and final submission are later publication steps. This preparation does not imply that they have occurred. Willy's requested contribution statement is retained: he directed the project; ChatGPT/Codex did the mathematical, computational, formal and manuscript work.
