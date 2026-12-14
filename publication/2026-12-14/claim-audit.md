# Claim and proof correspondence

## Conclusion

The strongest closed principal theorem is degree_twelve_explicit_counterexample in ExplicitTarget.lean. It has no mathematical hypotheses. It produces genuine fields K and L with Mathlib Field and NumberField instances, total reality, rational degree twelve, no ring equivalence, equal NumberField.Units.regulator values, explicit enumerations of all complex embeddings, and a real linear isometric equivalence that maps the full logarithmic range of ring-of-integers units onto the other full range. The map is equal in those enumerations to Twin.Explicit.realMatrix. The separate closed degree_twelve_matrix_certificate proves the rational matrix's orthogonality, exact order three, preservation of the all-ones vector and denominator-four formula.

The theorem statements are transcribed without abbreviation into claims.json. [ExplicitTarget.lean at the preparation baseline](https://github.com/WillyNilsson/isometric-unit-lattices-lean/blob/19a75b2da0759f3f6d3324fb5dddc4cf44b0805b/ExplicitTarget.lean) is the authoritative formal statement.

## Why this has the intended mathematical meaning

The simpler degree_twelve_counterexample states the central refutation using only Mathlib concepts. It does not redefine number fields, ring integers, units, logarithms, Euclidean spaces or isometries. Its quantified units are all elements of (O K) units, where O K is Mathlib's ring of integers. Its coordinates range over every ring homomorphism K to the complex numbers. Its norm is the usual complex norm and its logarithm is Real.log. Total reality identifies these coordinates with all real embeddings and therefore with the usual log-unit lattice. Equality of the image of the whole range gives both directions of the lattice correspondence.

A real linear isometric equivalence preserves inner products. Applied to a lattice basis, it gives a basis on the image with the same Gram matrix. This matches the isometry notion in Definition 3.3 of [Cruz](https://arxiv.org/html/2512.03432v2). Definition 3.4 there uses the full unit-group image; for totally real fields the complex-place weight is absent. Thus the semantic match does not require substituting a selected-unit lattice for the full lattice.

No ring equivalence is a standard statement of field nonisomorphism here. A unital field isomorphism in characteristic zero fixes the rationals, so this also excludes an isomorphism over Q.

## The construction is closed

Twin.fields in Twin/Local.lean constructs each model from a cubic field followed by two quadratic field extensions. Its nonsquare arguments use exact local reductions, Hensel lifting and Mathlib fields. Twin.noniso excludes every candidate homomorphism using the local witnesses. The principal targets invoke these constructions; they do not assume field existence or a separate model axiom.

Twin.Model.match_fourth transfers the fourth power of every unit. Twin.saturation uses Dirichlet's theorem, the rank eleven calculation and the residue characters to remove the possible index obstruction. Twin.Model.all_units applies that general saturation theorem to every unit, and Twin.Model.maps_onto applies it in both directions. The eleven listed units are finite witnesses used to prove saturation, not a premise that they already generate all units.

The regulator extension compares Mathlib's actual regulator through augmented logarithmic determinants and the integer subgroup-index formula. It transports fundamental families in both directions, obtains both inequalities and concludes equality. No regulator equality or arithmetic-equivalence assumption is supplied as a hypothesis. See [Twin/RegulatorInvariant.lean](https://github.com/WillyNilsson/isometric-unit-lattices-lean/blob/19a75b2da0759f3f6d3324fb5dddc4cf44b0805b/Twin/RegulatorInvariant.lean) and [Twin/Regulator.lean](https://github.com/WillyNilsson/isometric-unit-lattices-lean/blob/19a75b2da0759f3f6d3324fb5dddc4cf44b0805b/Twin/Regulator.lean).

The matrix order statement belongs to the matrix after common coordinate identifications. It does not mean that one composes an inter-field isometry three times without identifying its distinct source and target spaces.

## Named conjecture and limits

The relevant named claim is the unnumbered conjecture immediately following Corollary C in Section 1.1.2 of [Cruz, version 2](https://arxiv.org/html/2512.03432v2): the isometry class of a totally real field's log-unit lattice should determine the field. The independent source read on 14 December 2026 checked that paragraph and Definitions 3.3 and 3.4. The closed core target provides a direct counterexample.

Cruz's separate Theorem D assumes weak Schanuel and restricts to real Galois extensions of degree greater than three. The manuscript's non-Galois pair does not contradict that theorem. The construction itself uses no transcendence hypothesis.

The manuscript also proves equality of the Dedekind zeta functions and class numbers by written arguments. Those are not conclusions of the Lean targets. No minimum-degree result, infinite family or exhaustive novelty review is asserted.

## Verification evidence and trust boundary

The current preparation reran the standard-library Python finite verifier. Its independent implementation checked generic polynomial division, finite square sets, the two integer determinants, and the rational matrix on all twelve character-basis vectors. These checks complement the formal proof; they do not by themselves prove the main theorem.

The source scan found no custom axiom declaration, sorry, admit, native_decide, unsafe or equivalent execution escape in the 24 authored Lean modules. The repository's broader source screen, five negative controls and all source digests passed. Finite Lean calculations use ordinary decide or decide +kernel. Resource-limit settings raise elaboration limits; they do not bypass proof checking.

The archived 13 December full fresh kernel replay is source-pinned and its log hash matches its receipt. A new examination of its unprefixed axiom-report lines found exactly the 216 names in theorems.list and only Classical.choice, Quot.sound and propext. Prefixed repetitions from lake-build diagnostics were excluded from that count. This is a new examination of historical evidence, not a new Lean execution.

The live certXiv v2 status observed by the supervisor on 14 December lists TCB-0 at 89eecfe1581616e975f68ff172aeda472eaa7bec with 15 of 15 registered declarations checked. Those fifteen registered claims are not the same quantity as the repository's 216 named-theorem audit. Earlier v1's separate build and module-checking job remains historical. Current proof/build inputs match both editions exactly.

The archived fresh replay reused matching cached dependency artifacts; it was not a full Mathlib source rebuild or a second Lean-kernel implementation. Current preparation supplied AI source review and finite reproduction. No independent human expert proof review is claimed.
