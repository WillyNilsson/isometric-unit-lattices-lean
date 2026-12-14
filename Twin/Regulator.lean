module

public import Twin.Explicit
public import Twin.RegulatorInvariant

/-!
# Equality of the actual regulators of the two constructed fields

The general invariant is applied to the already proved full-unit matrix
transport. No regulator equality or arithmetic-equivalence assumption is
used as an input.
-/

@[expose] public noncomputable section
namespace Twin.Explicit

open NumberField NumberField.InfinitePlace NumberField.Units Matrix
open scoped NumberField Classical

def optionOrder : Option (Fin 11) ≃ Grid := Fintype.equivOfCardEq (by decide)

def regulatorMatrix : Matrix (Option (Fin 11)) (Option (Fin 11)) ℝ :=
  realMatrix.submatrix optionOrder optionOrder

theorem regulatorMatrix_abs_det : |regulatorMatrix.det| = 1 := by
  rw [regulatorMatrix, Matrix.det_submatrix_equiv_self, realMatrix_abs_det]

theorem regulatorMatrix_apply (x : Vec) :
    regulatorMatrix *ᵥ (fun i => x (optionOrder i)) =
      fun i => (realMatrix *ᵥ x) (optionOrder i) := by
  simpa only [regulatorMatrix, Function.comp_def, Equiv.apply_symm_apply] using
    Matrix.submatrix_mulVec_equiv realMatrix (fun i => x (optionOrder i))
      optionOrder optionOrder

theorem regulatorMatrix_ones : regulatorMatrix *ᵥ (fun _ => 1) = fun _ => 1 := by
  simpa only [realMatrix_ones] using regulatorMatrix_apply (fun _ => 1)

section Fields
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

def infiniteOrder {e : Bool} (D : Model e K) : Grid ≃ InfinitePlace K := by
  letI := D.real
  exact D.order.trans {
    toFun := InfinitePlace.mk
    invFun := InfinitePlace.embedding
    left_inv := fun φ => embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)
    right_inv := InfinitePlace.mk_embedding }

theorem infiniteOrder_apply {e : Bool} (D : Model e K) (z : Grid) (x : K) :
    infiniteOrder D z x = ‖D.order z x‖ := rfl

theorem ordered_logs {e : Bool} (D : Model e K) (u : (𝓞 K)ˣ) :
    RegulatorInvariant.logs (optionOrder.trans (infiniteOrder D)) u =
      fun i => D.data (u : K) (optionOrder i) := by
  funext i
  change Real.log ‖D.order (optionOrder i) (u : K)‖ = D.data (u : K) (optionOrder i)
  exact (congrFun (data_eq_log_norm D u) (optionOrder i)).symm

/-- Regulator equality for every realization of the displayed radical models. -/
theorem model_regulators (D : Model true K) (E : Model false L) :
    regulator K = regulator L := by
  letI := D.real
  letI := E.real
  apply RegulatorInvariant.regulator_eq (optionOrder.trans (infiniteOrder D))
    (optionOrder.trans (infiniteOrder E)) regulatorMatrix
    regulatorMatrix_abs_det regulatorMatrix_ones
  · intro u
    have hm : realMatrix *ᵥ D.data (u : K) ∈
        Set.range (fun v : (𝓞 L)ˣ => E.data (v : L)) := by
      rw [← matrix_maps_all_units D E]
      exact ⟨D.data (u : K), ⟨u, rfl⟩, rfl⟩
    obtain ⟨v, hv⟩ := hm
    change E.data (v : L) = realMatrix *ᵥ D.data (u : K) at hv
    refine ⟨v, ?_⟩
    rw [ordered_logs, ordered_logs, regulatorMatrix_apply]
    exact congrArg (fun x : Vec => fun i => x (optionOrder i)) hv
  · intro v
    have hm : E.data (v : L) ∈ Set.range (fun v : (𝓞 L)ˣ => E.data (v : L)) := ⟨v, rfl⟩
    rw [← matrix_maps_all_units D E] at hm
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hm
    change realMatrix *ᵥ D.data (u : K) = E.data (v : L) at hu
    refine ⟨u, ?_⟩
    rw [ordered_logs, ordered_logs, regulatorMatrix_apply]
    exact congrArg (fun x : Vec => fun i => x (optionOrder i)) hu.symm

end Fields

theorem counterexample_with_regulator :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : NumberField K) (_ : NumberField L),
      IsTotallyReal K ∧ IsTotallyReal L ∧
      Module.finrank ℚ K = 12 ∧ Module.finrank ℚ L = 12 ∧
      (¬ Nonempty (K ≃+* L)) ∧ regulator K = regulator L ∧
      ∃ (σ : Grid ≃ (K →+* ℂ)) (τ : Grid ≃ (L →+* ℂ))
        (T : Ambient K ≃ₗᵢ[ℝ] Ambient L),
        T '' logUnitLattice K = logUnitLattice L ∧
        ∀ x : Ambient K, (fun z => T x (τ z)) = realMatrix *ᵥ (fun z => x (σ z)) := by
  obtain ⟨K, _, _, ⟨D⟩⟩ := fields true
  obtain ⟨L, _, _, ⟨E⟩⟩ := fields false
  exact ⟨K, L, inferInstance, inferInstance, inferInstance, inferInstance,
    D.real, E.real, D.dim, E.dim, fun ⟨i⟩ => noniso D E i.toRingHom,
    model_regulators D E, D.order, E.order, D.matching E, D.maps_onto E,
    matching_coordinates D E⟩

end Twin.Explicit
