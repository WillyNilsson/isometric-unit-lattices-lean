module

public import Twin.Fourth
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/

/-!
The final statement uses all complex embeddings of a totally real field
and the ordinary Euclidean norm. It requests a linear isometric equivalence
on the entire ambient space, carrying the exact range of all units onto
the other range. There is no unital ring map from
the first to the second.
-/
@[expose] public noncomputable section
namespace Twin
open NumberField
open scoped NumberField

abbrev Ambient (K : Type) [Field K] := EuclideanSpace ℝ (K →+* ℂ)

def vector {K : Type} [Field K] (x : (𝓞 K)ˣ) : Ambient K :=
  WithLp.toLp 2 (fun σ : K →+* ℂ => Real.log ‖σ (x : K)‖)

def logUnitLattice (K : Type) [Field K] : Set (Ambient K) :=
  Set.range (fun x : (𝓞 K)ˣ => vector x)

namespace Model
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {e f : Bool} (D : Model e K) (E : Model f L)

def basisChange : Ambient K ≃ₗᵢ[ℝ] EuclideanSpace ℝ Grid where
  toLinearEquiv :=
    (((WithLp.linearEquiv 2 ℝ ((K →+* ℂ) → ℝ)).trans (coord D.order)).trans
        (align e)).trans (WithLp.linearEquiv 2 ℝ Vec).symm
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    change energy (align e (coord D.order (fun i => x i))) = energy (fun i => x i)
    rw [align_energy,coord_energy]

theorem basis_vector (x : (𝓞 K)ˣ) :
    D.basisChange (vector x) = WithLp.toLp 2 (D.profile (x:K)) := by
  have H : coord D.order (fun σ : K →+* ℂ => Real.log ‖σ (x:K)‖) = D.data (x:K) := by
    funext ⟨i,α,β⟩
    change Real.log ‖(D.emb i α β (x:K) : ℂ)‖ = Real.log (D.emb i α β (x:K))
    rw [Complex.norm_real,Real.norm_eq_abs,Real.log_abs]
  exact congrArg (fun z => WithLp.toLp 2 (align e z)) H

def matching : Ambient K ≃ₗᵢ[ℝ] Ambient L := D.basisChange.trans E.basisChange.symm

theorem maps_onto :
    D.matching E '' logUnitLattice K = logUnitLattice L := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    obtain ⟨y,hy,h⟩ := D.all_units E x
    refine ⟨hy.put,?_⟩
    apply E.basisChange.injective
    change E.basisChange (vector hy.put) =
      E.basisChange (E.basisChange.symm (D.basisChange (vector x)))
    rw [E.basisChange.apply_symm_apply,basis_vector,basis_vector,Good.put_coe,h]
  · rintro _ ⟨y,rfl⟩
    obtain ⟨x,hx,h⟩ := E.all_units D y
    refine ⟨vector hx.put,⟨hx.put,rfl⟩,?_⟩
    apply E.basisChange.injective
    change E.basisChange (E.basisChange.symm (D.basisChange (vector hx.put))) =
      E.basisChange (vector y)
    rw [E.basisChange.apply_symm_apply,basis_vector,basis_vector,Good.put_coe,h]

end Model

/-- Two nonisomorphic totally real degree-twelve fields with isometric log-unit lattices. -/
theorem counterexample :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : NumberField K) (_ : NumberField L),
      IsTotallyReal K ∧ IsTotallyReal L ∧
      Module.finrank ℚ K = 12 ∧ Module.finrank ℚ L = 12 ∧
      (¬ Nonempty (K ≃+* L)) ∧
      ∃ T : Ambient K ≃ₗᵢ[ℝ] Ambient L, T '' logUnitLattice K = logUnitLattice L := by
  obtain ⟨K,_,_,⟨D⟩⟩ := fields true
  obtain ⟨L,_,_,⟨E⟩⟩ := fields false
  exact ⟨K,L,inferInstance,inferInstance,inferInstance,inferInstance,
    D.real,E.real,D.dim,E.dim,fun ⟨i⟩ => noniso D E i.toRingHom,D.matching E,D.maps_onto E⟩

end Twin
