module

public import IsometryTarget
public import Twin.Regulator

@[expose] public section

/-!
# Explicit degree-twelve counterexample, including regulator equality

The original target is preserved. This target adds the exact rational
coordinate matrix and equality of the actual Mathlib regulators.
The matrix is defined by the Kronecker-sum formula in `Twin.RationalMatrix`.
The Dedekind zeta function and class number assertions are not included.
-/

open NumberField Matrix
open scoped NumberField

/-- Exact identities for the printed rational matrix. -/
theorem degree_twelve_matrix_certificate :
    Twin.Explicit.rationalMatrix.transpose * Twin.Explicit.rationalMatrix = 1 ∧
    Twin.Explicit.rationalMatrix ^ 3 = 1 ∧
    orderOf Twin.Explicit.rationalMatrix = 3 ∧
    Twin.Explicit.rationalMatrix *ᵥ (fun _ => 1) = (fun _ => 1) ∧
    Twin.Explicit.rationalMatrix =
      fun i j => (Twin.Explicit.integralNumerator i j : ℚ) / 4 :=
  ⟨Twin.Explicit.rationalMatrix_orthogonal, Twin.Explicit.rationalMatrix_cube,
    Twin.Explicit.rationalMatrix_order, Twin.Explicit.rationalMatrix_ones,
    Twin.Explicit.rationalMatrix_quarters⟩

/-- No hypotheses: the full lattices, exact coordinate formula, and actual regulators. -/
theorem degree_twelve_explicit_counterexample :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : NumberField K) (_ : NumberField L),
      IsTotallyReal K ∧ IsTotallyReal L ∧
      Module.finrank ℚ K = 12 ∧ Module.finrank ℚ L = 12 ∧
      (¬ Nonempty (K ≃+* L)) ∧ NumberField.Units.regulator K = NumberField.Units.regulator L ∧
      ∃ (σ : ZMod 3 × (Bool × Bool) ≃ (K →+* ℂ))
        (τ : ZMod 3 × (Bool × Bool) ≃ (L →+* ℂ))
        (T : EuclideanSpace ℝ (K →+* ℂ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (L →+* ℂ)),
        T '' Set.range (fun u : (𝓞 K)ˣ =>
          WithLp.toLp 2 (fun φ : K →+* ℂ => Real.log ‖φ (u : K)‖)) =
          Set.range (fun v : (𝓞 L)ˣ =>
          WithLp.toLp 2 (fun ψ : L →+* ℂ => Real.log ‖ψ (v : L)‖)) ∧
        ∀ x : EuclideanSpace ℝ (K →+* ℂ), (fun z => T x (τ z)) =
          Twin.Explicit.realMatrix *ᵥ (fun z => x (σ z)) :=
  Twin.Explicit.counterexample_with_regulator

set_option pp.funBinderTypes true in
set_option pp.piBinderTypes true in
#check degree_twelve_explicit_counterexample
#print axioms degree_twelve_matrix_certificate
#print axioms degree_twelve_explicit_counterexample
