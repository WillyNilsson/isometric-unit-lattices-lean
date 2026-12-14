module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.LinearCombination

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/

@[expose] public noncomputable section
namespace Twin
open NumberField
open scoped NumberField
abbrev U (K : Type*) [Field K] := (𝓞 K)ˣ

section
variable {G : Type*} [CommGroup G]
def patt {A : Type*} [Fintype A] (w : A → G) (a : A → Bool) : G :=
  ∏ i, if a i then w i else 1

theorem patt_zpow {A : Type*} [Fintype A] (w : A → G) (n : A → ℤ) :
    ∃ (a : A → Bool) (z : G), (∏ i, w i ^ n i) = patt w a * z ^ 2 := by
  refine ⟨fun i => decide (n i % 2 = 1), ∏ i, w i ^ (n i / 2), ?_⟩
  rw [patt,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [decide_eq_true_eq]
  have h2 : (w i ^ (n i / 2)) ^ (2:ℕ) = w i ^ (n i / 2 * 2) := by
    rw [zpow_mul,zpow_ofNat]
  rw [h2]
  split
  · have h' : n i = 1 + n i / 2 * 2 := by omega
    calc
      _ = w i ^ (1+n i / 2 * 2) := congrArg (fun a : ℤ => w i ^ a) h'
      _ = _ := by rw [zpow_add,zpow_one]
  · rw [one_mul]
    congr 1
    omega

theorem patt_detect {p : ℕ} (f : G →* ZMod p) (w : Fin 11 → G)
    (i : Fin 11) (hd : ∀ j, f (w j) = if i=j then -1 else 1) (a : Fin 11 → Bool) :
    f (patt w a) = if a i then -1 else 1 := by
  rw [patt,map_prod,Finset.prod_eq_single i]
  · simp [apply_ite f,hd]
  · intro j _ hj
    simp [apply_ite f,hd,Ne.symm hj]
  · simp

end

variable {K : Type*} [Field K]

def Signal (w : Fin 11 → U K) : Prop :=
  ∀ i : Fin 11, ∃ (p : ℕ) (f : U K →* ZMod p), (-1:ZMod p) ≠ 1 ∧ f (-1) = 1 ∧
    (∀ x, f (x^2) = 1) ∧ (∀ j, f (w j) = if i=j then -1 else 1)

variable [NumberField K]
theorem signs (g : K →+* ℝ) (t : NumberField.Units.torsion K) :
    (t : U K) = 1 ∨ (t : U K) = -1 := by
  have ht := (NumberField.Units.mem_torsion K).mp t.2
    (InfinitePlace.mk (Complex.ofRealHom.comp g))
  change ‖((g ((t : U K) : K) : ℝ) : ℂ)‖ = 1 at ht
  rw [Complex.norm_real,Real.norm_eq_abs] at ht
  have eq : g ((t : U K) : K) = 1 ∨ g ((t : U K) : K) = -1 := by
    rw [← abs_one (α := ℝ)] at ht
    exact abs_eq_abs.mp ht
  rcases eq with h|h
  · left
    apply NumberField.Units.coe_injective K
    apply g.injective
    change g ((t:U K) : K) = g 1
    rw [map_one,h]
  · right
    apply NumberField.Units.coe_injective K
    apply g.injective
    change g ((t:U K) : K) = g (-1)
    rw [map_neg,map_one,h]

theorem rank11 (hd : Module.finrank ℚ K = 12) (hr : NumberField.IsTotallyReal K) :
    NumberField.Units.rank K = 11 := by
  have n := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hn := (NumberField.nrComplexPlaces_eq_zero_iff).mpr hr
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

theorem dirs (g : K →+* ℝ) (x : U K) :
    ∃ (a : Fin (NumberField.Units.rank K) → Bool) (t z : U K),
      (t = 1 ∨ t = -1) ∧
      x = t * patt (NumberField.Units.fundSystem K) a * z^2 := by
  obtain ⟨⟨t,n⟩,eq,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
  change x = (t:U K) * ∏ i, NumberField.Units.fundSystem K i ^ n i at eq
  obtain ⟨a,z,haz⟩ := patt_zpow (NumberField.Units.fundSystem K) n
  exact ⟨a,t,z,signs g t,by rw [eq,haz,mul_assoc]⟩

theorem saturation (g : K →+* ℝ) (hr : NumberField.Units.rank K = 11)
    (w : Fin 11 → U K) (hw : Signal w)
    (P : U K → Prop) (h1 : P 1) (hm : P (-1))
    (mul : ∀ x y, P x → P y → P (x*y)) (inv : ∀ x, P x → P x⁻¹)
    (h4 : ∀ x, P (x^4)) (gen : ∀ i, P (w i)) :
    ∀ x, P x := by
  classical
  choose a t z ht he using dirs g
  let code := fun b => a (patt w b)
  have hc : Function.Injective code := by
    intro b c h
    funext i
    obtain ⟨p,f,hn,hneg,hsq,hd⟩ := hw i
    have H (l : Fin 11 → Bool) :
        (if l i then (-1:ZMod p) else 1) =
          f (patt (NumberField.Units.fundSystem K) (code l)) := by
      have hh : f (t (patt w l)) = 1 := by
        rcases ht (patt w l) with h'|h' <;> simp [h',hneg]
      have h' := congrArg f (he (patt w l))
      rw [patt_detect f w i hd l,map_mul,map_mul,hh,hsq,mul_one,one_mul] at h'
      exact h'
    have hbc := (H b).trans ((congrArg (fun y => f (patt
        (NumberField.Units.fundSystem K) y)) h).trans (H c).symm)
    cases hb : b i <;> cases hci : c i <;> simp [hb,hci,hn,Ne.symm hn] at hbc ⊢
  have onto : Function.Surjective code :=
    ((Fintype.bijective_iff_injective_and_card code).2
      ⟨hc,by rw [hr]⟩).surjective
  have hs (x : U K) : P (t x) := by
    rcases ht x with H|H <;> rw [H] <;> assumption
  have hb (b : Fin 11 → Bool) : P (patt w b) := by
    unfold patt
    apply Finset.prod_induction _ P mul h1
    intro i _
    split
    · exact gen i
    · exact h1
  have pass (x : U K) : ∃ y v : U K, P y ∧ x = y*v^2 := by
    obtain ⟨b,hb'⟩ := onto (a x)
    let u := patt w b
    change a u = a x at hb'
    refine ⟨t x * (t u)⁻¹ * u, z x * (z u)⁻¹,
      mul _ _ (mul _ _ (hs x) (inv _ (hs u))) (hb b), ?_⟩
    have hu := he u
    rw [hb'] at hu
    calc
      x = t x * patt (NumberField.Units.fundSystem K) (a x) * z x^2 := he x
      _ = _ := by
        conv_rhs => arg 1; arg 2; rw [hu]
        rw [mul_pow,inv_pow]
        calc
          _ = t x * (patt (NumberField.Units.fundSystem K) (a x)) * z x ^ 2 *
                ((t u)⁻¹ * t u) * (z u ^ 2 * (z u ^ 2)⁻¹) := by simp
          _ = _ := by simp only [mul_assoc,mul_comm,mul_left_comm]
  intro x
  obtain ⟨y,v,hy,hx⟩ := pass x
  obtain ⟨r,s,hr',hv⟩ := pass v
  rw [hx,hv,mul_pow,← pow_mul,show 2*2=4 by decide]
  exact mul _ _ hy (mul _ _ (by rw [sq];exact mul _ _ hr' hr') (h4 s))

end Twin
