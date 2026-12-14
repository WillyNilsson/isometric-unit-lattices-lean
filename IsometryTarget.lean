module

public import Twin

@[expose] public section

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/

/-!
This is the public-facing target. Its statement expands the two log-unit
lattices, the quotient by signs being automatic from the norm.
No project-specific abbreviation occurs in the statement.
-/
open NumberField
open scoped NumberField

theorem degree_twelve_counterexample :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : NumberField K) (_ : NumberField L),
      IsTotallyReal K ∧ IsTotallyReal L ∧
      Module.finrank ℚ K = 12 ∧ Module.finrank ℚ L = 12 ∧
      (¬ Nonempty (K ≃+* L)) ∧
      ∃ T : EuclideanSpace ℝ (K →+* ℂ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (L →+* ℂ),
        T '' Set.range (fun u : (𝓞 K)ˣ =>
          WithLp.toLp 2 (fun σ : K →+* ℂ => Real.log ‖σ (u : K)‖)) =
          Set.range (fun v : (𝓞 L)ˣ =>
          WithLp.toLp 2 (fun τ : L →+* ℂ => Real.log ‖τ (v : L)‖)) :=
  Twin.counterexample

set_option pp.funBinderTypes true in
set_option pp.piBinderTypes true in
#check degree_twelve_counterexample
#print axioms degree_twelve_counterexample
