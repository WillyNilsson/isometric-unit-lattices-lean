module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Units.Basic

/-!
# Nonisomorphic totally real fields with isometric full log-unit lattices

This statement is independent of the proof development: it imports only
canonical Mathlib and uses ordinary number fields, their entire rings of
integers, all units, all complex embeddings, and the Euclidean norm.

The logarithmic unit lattice of a totally real number field `K` is the range
of `u ↦ (log ‖σ(u)‖)σ` for every unit of its full ring of integers. In a totally
real field all the complex embeddings have real image, so these coordinates
are the usual logarithms of absolute values. The absolute value removes the
torsion signs automatically. Equality of ranges below asserts transport of
the whole unit lattice, not just a finite-index subgroup of displayed units.

The theorem disproves determination of a totally real number field by the
Euclidean isometry class of this lattice. The constructed fields have degree
twelve and are non-Galois. This is separate from results restricted to Galois
fields or conditional on transcendence conjectures. Minimal degree and an
infinite family are not asserted.

The question is attributed to José Cruz, arXiv:2512.03432v2, page 3 after
Corollary C. The original verified construction and its arithmetic context
are preserved in the repository's history and manuscript. Willy Nilsson
directed the project; ChatGPT/Codex performed the mathematics and Lean work.
-/

open NumberField
open scoped NumberField

namespace IsometricUnits

/-- Two totally real degree-twelve number fields are not ring-isomorphic,
yet a real linear isometric equivalence of their entire embedding-coordinate
spaces carries one full logarithmic unit lattice exactly onto the other.
There are no mathematical hypotheses or project-specific definitions. -/
public theorem degree_twelve_counterexample :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : NumberField K) (_ : NumberField L),
      IsTotallyReal K ∧ IsTotallyReal L ∧
      Module.finrank ℚ K = 12 ∧ Module.finrank ℚ L = 12 ∧
      (¬ Nonempty (K ≃+* L)) ∧
      ∃ T : EuclideanSpace ℝ (K →+* ℂ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (L →+* ℂ),
        T '' Set.range (fun u : (𝓞 K)ˣ =>
          WithLp.toLp 2 (fun σ : K →+* ℂ => Real.log ‖σ (u : K)‖)) =
          Set.range (fun v : (𝓞 L)ˣ =>
          WithLp.toLp 2 (fun τ : L →+* ℂ => Real.log ‖τ (v : L)‖)) := by
  sorry

end IsometricUnits
