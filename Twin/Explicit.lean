module

public import Twin.Main
public import Twin.RealMatrix

@[expose] public noncomputable section
namespace Twin.Explicit

open Matrix

/-- The coordinate map already used by the full-unit-lattice matching. -/
def action : Vec ≃ₗ[ℝ] Vec := (align true).trans (align false).symm

theorem action_apply (x : Vec) : action x =
    four (fun z => four x (z.1 + slide false z.2.1 z.2.2 -
      slide true z.2.1 z.2.2, z.2)) := rfl

theorem sum_cubic {R : Type*} [AddCommMonoid R] (f : I → R) :
    ∑ i, f i = f 0 + f 1 + f (-1) := by
  exact Fin.sum_univ_three f

/-- Equality with the actual coordinate map used in `Model.matching`. -/
theorem action_matrix (x : Vec) : realMatrix *ᵥ x = action x := by
  funext z
  rcases z with ⟨i, α, β⟩
  rcases finiteI i with rfl | rfl | rfl <;> cases α <;> cases β <;>
    norm_num [Matrix.mulVec, dotProduct, realMatrix_quarters,
      Fintype.sum_prod_type, sum_cubic, integralNumerator,
      action_apply, four, slide, side, sg,
      show (1 + 1 : I) = -1 by decide,
      show ((-1) + (-1) : I) = 1 by decide,
      show (-1 : I) ≠ 1 by decide] <;>
    norm_num [show (2 : I) = -1 by decide,
      show (-2 : I) = 1 by decide,
      show (1 : I) ≠ -1 by decide] <;>
    ring_nf <;>
    simp only [show (2 : I) = -1 by decide,
      show (-2 : I) = 1 by decide,
      show (1 : I) ≠ -1 by decide,
      show (-1 : I) ≠ 0 by decide,
      show (0 : I) ≠ -1 by decide, if_false, if_true] <;>
    ring_nf <;> simp only [ite_true] <;> ring

theorem action_energy (x : Vec) : energy (action x) = energy x := by
  calc
    energy (action x) = energy (align false (action x)) := (align_energy false _).symm
    _ = energy (align true x) := congrArg energy ((align false).apply_symm_apply _)
    _ = energy x := align_energy true x

open NumberField
open scoped NumberField

section Fields
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable (D : Model true K) (E : Model false L)

/-- The matrix acts on every unit, using the proved saturation theorem. -/
theorem matrix_maps_all_units :
    (fun x : Vec => realMatrix *ᵥ x) ''
      Set.range (fun u : (𝓞 K)ˣ => D.data (u : K)) =
      Set.range (fun v : (𝓞 L)ˣ => E.data (v : L)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    obtain ⟨v, hv, h⟩ := D.all_units E u
    refine ⟨hv.put, ?_⟩
    change E.data (hv.put : L) = realMatrix *ᵥ D.data (u : K)
    rw [Good.put_coe, action_matrix]
    apply (align false).injective
    change align false (E.data v) =
      align false ((align false).symm (align true (D.data (u : K))))
    rw [LinearEquiv.apply_symm_apply]
    exact h
  · rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu, h⟩ := E.all_units D v
    refine ⟨D.data u, ⟨hu.put, by change D.data (hu.put : K) = D.data u; rw [Good.put_coe]⟩, ?_⟩
    change realMatrix *ᵥ D.data u = E.data (v : L)
    rw [action_matrix]
    apply (align false).injective
    change align false ((align false).symm (align true (D.data u))) =
      align false (E.data (v : L))
    rw [LinearEquiv.apply_symm_apply]
    exact h

theorem data_eq_log_norm {e : Bool} (M : Model e K) (u : (𝓞 K)ˣ) :
    M.data (u : K) = fun z : Grid => Real.log ‖M.order z (u : K)‖ := by
  funext ⟨i, α, β⟩
  change Real.log (M.emb i α β (u : K)) =
    Real.log ‖(M.emb i α β (u : K) : ℂ)‖
  rw [Complex.norm_real, Real.norm_eq_abs, Real.log_abs]

/-- The displayed formula on the actual embeddings of the two fields. -/
theorem matrix_maps_log_lattices :
    (fun x : Vec => realMatrix *ᵥ x) ''
      Set.range (fun u : (𝓞 K)ˣ => fun z : Grid => Real.log ‖D.order z (u : K)‖) =
      Set.range (fun v : (𝓞 L)ˣ => fun z : Grid => Real.log ‖E.order z (v : L)‖) := by
  simpa only [data_eq_log_norm] using matrix_maps_all_units D E

/-- The matrix is exactly the existing ambient linear isometry in these coordinates. -/
theorem matching_coordinates (x : Ambient K) :
    (fun z : Grid => D.matching E x (E.order z)) =
      realMatrix *ᵥ (fun z : Grid => x (D.order z)) := by
  rw [action_matrix]
  change coord E.order ((coord E.order).symm
    ((align false).symm (align true (coord D.order (fun σ => x σ))))) =
    action (coord D.order (fun σ => x σ))
  rw [LinearEquiv.apply_symm_apply]
  rfl

end Fields

/-- A closed existence result linking the explicit matrix to genuine full log-unit lattices. -/
theorem counterexample :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : NumberField K) (_ : NumberField L),
      IsTotallyReal K ∧ IsTotallyReal L ∧
      Module.finrank ℚ K = 12 ∧ Module.finrank ℚ L = 12 ∧
      (¬ Nonempty (K ≃+* L)) ∧
      ∃ (σ : Grid ≃ (K →+* ℂ)) (τ : Grid ≃ (L →+* ℂ))
        (T : Ambient K ≃ₗᵢ[ℝ] Ambient L),
        T '' logUnitLattice K = logUnitLattice L ∧
        ∀ x : Ambient K, (fun z => T x (τ z)) = realMatrix *ᵥ (fun z => x (σ z)) := by
  obtain ⟨K, _, _, ⟨D⟩⟩ := fields true
  obtain ⟨L, _, _, ⟨E⟩⟩ := fields false
  exact ⟨K, L, inferInstance, inferInstance, inferInstance, inferInstance,
    D.real, E.real, D.dim, E.dim, fun ⟨i⟩ => noniso D E i.toRingHom,
    D.order, E.order, D.matching E, D.maps_onto E, matching_coordinates D E⟩

end Twin.Explicit
