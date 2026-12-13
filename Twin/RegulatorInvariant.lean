module

public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Regulator invariance under a full logarithmic lattice transport

This is a general lemma about genuine units and the Mathlib regulator.
It uses the augmented logarithmic determinant and the integral subgroup
index formula, rather than assuming a covolume interpretation of the
particular embedding coordinates.
-/

@[expose] public noncomputable section
namespace Twin.RegulatorInvariant

open NumberField NumberField.InfinitePlace NumberField.Units Matrix
open scoped NumberField Classical

variable {n : ℕ} {K L : Type*} [Field K] [NumberField K] [IsTotallyReal K]
  [Field L] [NumberField L] [IsTotallyReal L]

abbrev Index (n : ℕ) := Option (Fin n)

def logs (e : Index n ≃ InfinitePlace K) (u : (𝓞 K)ˣ) : Index n → ℝ :=
  fun i => Real.log (e i (u : K))

def augmented (e : Index n ≃ InfinitePlace K) (u : Fin n → (𝓞 K)ˣ) :
    Matrix (Index n) (Index n) ℝ :=
  fun i j => Option.elim i 1 (fun k => logs e (u k) j)

theorem rank_eq (e : Index n ≃ InfinitePlace K) : rank K = n := by
  rw [rank, ← Fintype.card_congr e]
  simp [Index]

theorem degree_eq (e : Index n ≃ InfinitePlace K) : Module.finrank ℚ K = n + 1 := by
  calc
    Module.finrank ℚ K = ∑ w : InfinitePlace K, mult w := sum_mult_eq.symm
    _ = Fintype.card (InfinitePlace K) := by simp [IsTotallyReal.mult_eq]
    _ = n + 1 := by simpa [Index] using (Fintype.card_congr e).symm

def actualFamily (e : Index n ≃ InfinitePlace K) (u : Fin n → (𝓞 K)ˣ) :
    Fin (rank K) → (𝓞 K)ˣ := fun i => u (finCongr (rank_eq e) i)

def familyReg (e : Index n ≃ InfinitePlace K) (u : Fin n → (𝓞 K)ˣ) : ℝ :=
  regOfFamily (actualFamily e u)

def tail (e : Index n ≃ InfinitePlace K) : Fin n ≃ {w : InfinitePlace K // w ≠ e none} :=
  Equiv.optionSubtype (e none) ⟨e, rfl⟩

theorem tail_apply (e : Index n ≃ InfinitePlace K) (i : Fin n) :
    (tail e i : InfinitePlace K) = e (some i) := rfl

theorem familyReg_augmented (e : Index n ≃ InfinitePlace K) (u : Fin n → (𝓞 K)ˣ) :
    (n + 1 : ℝ) * familyReg e u = |(augmented e u).det| := by
  classical
  let a : {w : InfinitePlace K // w ≠ e none} ≃ Fin (rank K) :=
    (tail e).symm.trans (finCongr (rank_eq e)).symm
  have h := finrank_mul_regOfFamily_eq_det (actualFamily e u) (e none) a
  rw [degree_eq e, ← Matrix.det_reindex_self e.symm] at h
  have hm : Matrix.reindex e.symm e.symm
      (Matrix.of fun i w : InfinitePlace K =>
        if hi : i = e none then (w.mult : ℝ)
        else w.mult * Real.log (w (actualFamily e u (a ⟨i, hi⟩)) : ℝ)) = augmented e u := by
    ext i j
    cases i with
    | none => simp [Matrix.reindex_apply, augmented, IsTotallyReal.mult_eq]
    | some i =>
      have hn : e (some i) ≠ e none := e.injective.ne (by simp)
      have ht : (tail e).symm ⟨e (some i), hn⟩ = i :=
        (tail e).symm_apply_apply i
      simp [Matrix.reindex_apply, augmented, logs, IsTotallyReal.mult_eq, hn,
        actualFamily, a, ht]
  rw [hm] at h
  simpa only [Nat.cast_add, Nat.cast_one, familyReg] using h

theorem augmented_transport (e : Index n ≃ InfinitePlace K)
    (f : Index n ≃ InfinitePlace L) (u : Fin n → (𝓞 K)ˣ) (v : Fin n → (𝓞 L)ˣ)
    (M : Matrix (Index n) (Index n) ℝ)
    (h1 : M *ᵥ (fun _ => 1) = fun _ => 1)
    (h : ∀ i, logs f (v i) = M *ᵥ logs e (u i)) :
    augmented f v = augmented e u * M.transpose := by
  ext i j
  cases i with
  | none =>
    have hj := congrFun h1 j
    simpa [augmented, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hj.symm
  | some i =>
    have hj := congrFun (h i) j
    simpa [augmented, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hj

theorem familyReg_transport (e : Index n ≃ InfinitePlace K)
    (f : Index n ≃ InfinitePlace L) (u : Fin n → (𝓞 K)ˣ) (v : Fin n → (𝓞 L)ˣ)
    (M : Matrix (Index n) (Index n) ℝ)
    (hdet : |M.det| = 1) (h1 : M *ᵥ (fun _ => 1) = fun _ => 1)
    (h : ∀ i, logs f (v i) = M *ᵥ logs e (u i)) :
    familyReg f v = familyReg e u := by
  apply mul_left_cancel₀ (show (n + 1 : ℝ) ≠ 0 by positivity)
  rw [familyReg_augmented, familyReg_augmented, augmented_transport e f u v M h1 h,
    Matrix.det_mul, Matrix.det_transpose, abs_mul, hdet, mul_one]

theorem regulator_le_family (e : Index n ≃ InfinitePlace K) (u : Fin n → (𝓞 K)ˣ)
    (h : 0 < familyReg e u) : regulator K ≤ familyReg e u := by
  let q := (Subgroup.closure (Set.range (actualFamily e u)) ⊔ torsion K).index
  have hq : familyReg e u / regulator K = (q : ℝ) := regOfFamily_div_regulator _
  have hqpos : (0 : ℝ) < q := by rw [← hq]; exact div_pos h (regulator_pos K)
  have hqnat : 1 ≤ q := Nat.succ_le_of_lt (by exact_mod_cast hqpos)
  have hratio : (1 : ℝ) ≤ familyReg e u / regulator K := by
    rw [hq]
    exact_mod_cast hqnat
  simpa only [one_mul] using (le_div_iff₀ (regulator_pos K)).mp hratio

def fundamental (e : Index n ≃ InfinitePlace K) : Fin n → (𝓞 K)ˣ :=
  fun i => fundSystem K ((finCongr (rank_eq e)).symm i)

theorem familyReg_fundamental (e : Index n ≃ InfinitePlace K) :
    familyReg e (fundamental e) = regulator K := by
  have h : actualFamily e (fundamental e) = fundSystem K := by
    funext i
    simp [actualFamily, fundamental]
  rw [familyReg, h, ← regulator_eq_regOfFamily_fundSystem]

/-- Full logarithmic transport by a determinant-one-in-absolute-value matrix
fixing the constant vector preserves the actual number-field regulator. -/
theorem regulator_eq (e : Index n ≃ InfinitePlace K) (f : Index n ≃ InfinitePlace L)
    (M : Matrix (Index n) (Index n) ℝ)
    (hdet : |M.det| = 1) (h1 : M *ᵥ (fun _ => 1) = fun _ => 1)
    (hforward : ∀ u : (𝓞 K)ˣ, ∃ v : (𝓞 L)ˣ, logs f v = M *ᵥ logs e u)
    (hbackward : ∀ v : (𝓞 L)ˣ, ∃ u : (𝓞 K)ˣ, logs f v = M *ᵥ logs e u) :
    regulator K = regulator L := by
  classical
  apply le_antisymm
  · choose u hu using fun i => hbackward (fundamental f i)
    have h := familyReg_transport e f u (fundamental f) M hdet h1 hu
    rw [familyReg_fundamental] at h
    rw [h]
    apply regulator_le_family
    rw [← h]
    exact regulator_pos L
  · choose v hv using fun i => hforward (fundamental e i)
    have h := familyReg_transport e f (fundamental e) v M hdet h1 hv
    rw [familyReg_fundamental] at h
    rw [← h]
    apply regulator_le_family
    rw [h]
    exact regulator_pos K

end Twin.RegulatorInvariant
