module

public import IsometryTarget

/-!
# Proof of the independent full-unit counterexample Challenge

This module deliberately does not import `IsometricUnitsChallenge`.
Comparator compares the identically named declarations in separate
environments. The proof uses the actual radical-field construction and
full-unit saturation in the migrated `Twin` development.
-/

open NumberField
open scoped NumberField

namespace IsometricUnits

/-- The complete degree-twelve counterexample, with all units and every
complex embedding, proved by the explicit arithmetic construction. -/
public theorem degree_twelve_counterexample :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : NumberField K) (_ : NumberField L),
      IsTotallyReal K ∧ IsTotallyReal L ∧
      Module.finrank ℚ K = 12 ∧ Module.finrank ℚ L = 12 ∧
      (¬ Nonempty (K ≃+* L)) ∧
      ∃ T : EuclideanSpace ℝ (K →+* ℂ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (L →+* ℂ),
        T '' Set.range (fun u : (𝓞 K)ˣ =>
          WithLp.toLp 2 (fun σ : K →+* ℂ => Real.log ‖σ (u : K)‖)) =
          Set.range (fun v : (𝓞 L)ˣ =>
          WithLp.toLp 2 (fun τ : L →+* ℂ => Real.log ‖τ (v : L)‖)) :=
  _root_.degree_twelve_counterexample

end IsometricUnits

#print axioms IsometricUnits.degree_twelve_counterexample
