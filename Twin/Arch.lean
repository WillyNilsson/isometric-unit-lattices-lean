module

public import Twin.Witness
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/

@[expose] public noncomputable section
namespace Twin
open NumberField
open scoped NumberField

abbrev Grid := I × Bool × Bool

theorem cube_real : ∃ t : ℝ, cubic t = 0 := by
  have hc : Continuous (cubic : ℝ → ℝ) := by unfold cubic;fun_prop
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (a := (1:ℝ)) (b := 2)
    (by norm_num) hc.continuousOn (show (0:ℝ) ∈ Set.Icc (cubic 1) (cubic 2) from by constructor <;> norm_num [cubic])
  exact ⟨x,hx⟩

def base (i : I) := rot i cube_real.choose
theorem fbase (i : I) : cubic (base i) = 0 := rot_cubic cube_real.choose_spec i

theorem rot_base (i j : I) : rot i (base j) = base (j+i) := by
  rw [base,rot_add cube_real.choose_spec,add_comm]
  rfl

theorem shift_turn (i : I) : turn (base i) = base (i+1) := rot_base 1 i

theorem not_fix {t : ℝ} (h : cubic t = 0) : turn t ≠ t := by
  intro eq
  have hj : (t-2)*(t+1) = 0 := by unfold turn at eq;linarith
  rcases mul_eq_zero.mp hj with ha|hb
  · rw [show t=2 by linarith] at h
    norm_num [cubic] at h
  · rw [show t= -1 by linarith] at h
    norm_num [cubic] at h

theorem finiteI (i : I) : i = 0 ∨ i = 1 ∨ i = -1 := by revert i;decide

theorem base_inj : Function.Injective base := by
  intro i j h
  have eq := congrArg (rot (-i)) h
  rw [rot_base,rot_base,add_neg_cancel] at eq
  rcases finiteI (j + -i) with h0|h1|h2
  · exact (sub_eq_zero.mp (show j-i=0 by rw [sub_eq_add_neg,h0])).symm
  · rw [h1] at eq
    exact ((not_fix cube_real.choose_spec) eq.symm).elim
  · rw [h2] at eq
    have e : cube_real.choose = turn (turn cube_real.choose) := eq
    have H := congrArg turn e
    rw [turn_cycle cube_real.choose_spec] at H
    exact (not_fix cube_real.choose_spec H).elim

theorem bpos (i : I) : 0 < b (base i) := by
  have he := fbase i
  have h : -2 < base i := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (show base i ≤ 0 by linarith)
        (show base i + 2 ≤ 0 by linarith)) (show base i - 1 ≤ 0 by linarith)
    unfold cubic at he
    linarith
  exact mul_pos (by linarith) (by linarith)

theorem apos (i : I) : 0 < a (base i) := by
  rw [a,shift_turn]
  exact mul_pos (bpos _) (bpos _)

theorem shpos (e : Bool) (i : I) : 0 < shared e (base i) := by
  cases e <;> simp only [shared,Bool.false_eq_true,ite_false,ite_true,shift_turn] <;> exact bpos _

def sg (α : Bool) : ℝ := if α then -1 else 1

@[simp] theorem sg_zero : sg false = 1 := rfl
@[simp] theorem sg_one : sg true = -1 := rfl
@[simp] theorem sg_sq (α : Bool) : (sg α)^2 = 1 := by cases α <;> norm_num
@[simp] theorem sg_not (α : Bool) : sg (!α) = -sg α := by cases α <;> norm_num
@[simp] theorem sg_xor (α β : Bool) : sg (α ^^ β) = sg α * sg β := by
  cases α <;> cases β <;> norm_num

def bit (k : I) (α β : Bool) := if k=0 then α else if k=1 then β else α ^^ β
def rt (k i : I) := Real.sqrt ((label k : ℝ) * a (base i))

theorem apos' (k i : I) : 0 < (label k : ℝ) * a (base i) := by
  apply mul_pos _ (apos i)
  unfold label
  split_ifs <;> norm_num

theorem rt_sq (k i : I) : rt k i ^ 2 = (label k : ℝ) * a (base i) :=
  Real.sq_sqrt (apos' k i).le

theorem rt_pos (k i : I) : 0 < rt k i := Real.sqrt_pos.2 (apos' k i)

theorem sign_cancel {k i : I} {α β : Bool}
    (h : sg α * rt k i = sg β * rt k i) : α = β := by
  have q := mul_right_cancel₀ (rt_pos k i).ne' h
  cases α <;> cases β <;> first | rfl | norm_num at q

theorem rzero (i : I) : rt 0 i ^2 = u (base i) := by
  rw [rt_sq]; norm_num [u,label]
theorem rone (e : Bool) (i : I) : rt 1 (i+side e) ^2 = v e (base i) := by
  rw [rt_sq,v,rot_base];norm_num [label]
theorem rtwo (e : Bool) (i : I) : rt (-1) (i+ -side e) ^2 = w e (base i) := by
  rw [rt_sq,w,rot_base]
  change ((87:ℕ):ℝ) * _ = _
  norm_num

theorem rprod (e : Bool) (i : I) :
    rt 0 i * rt 1 (i+side e) = shared e (base i) * rt (-1) (i+ -side e) := by
  apply (sq_eq_sq₀ (mul_pos (rt_pos _ _) (rt_pos _ _)).le
    (mul_pos (shpos e _) (rt_pos _ _)).le).mp
  rw [mul_pow,mul_pow,rzero,rone,rtwo,uv (fbase i)]

namespace Model
variable {K : Type} [Field K] [NumberField K] {e : Bool} (D : Model e K)

theorem embedding (i : I) (α β : Bool) : ∃ g : K →+* ℝ,
    g D.t = base i ∧ g D.r = sg α * rt 0 i ∧ g D.s = sg β * rt 1 (i+side e) :=
  D.lift ℝ _ _ _ (fbase i) (by rw [mul_pow,sg_sq,one_mul,rzero])
    (by rw [mul_pow,sg_sq,one_mul,rone])

def emb (i : I) (α β : Bool) := (D.embedding i α β).choose

@[simp] theorem emb_t (i : I) (α β : Bool) : D.emb i α β D.t = base i :=
  (D.embedding i α β).choose_spec.1
@[simp] theorem emb_r (i : I) (α β : Bool) : D.emb i α β D.r = sg α * rt 0 i :=
  (D.embedding i α β).choose_spec.2.1
@[simp] theorem emb_s (i : I) (α β : Bool) :
    D.emb i α β D.s = sg β * rt 1 (i+side e) :=
  (D.embedding i α β).choose_spec.2.2

@[simp] theorem emb_last (i : I) (α β : Bool) :
    D.emb i α β D.last = sg (α ^^ β) * rt (-1) (i+ -side e) := by
  apply mul_left_cancel₀ (shpos e i).ne'
  calc
    _ = D.emb i α β (D.r*D.s) := by rw [D.prod,map_mul,map_shared,emb_t]
    _ = _ := by
      rw [map_mul,emb_r,emb_s,sg_xor, mul_mul_mul_comm,rprod]
      ring

theorem emb_root (k i : I) (α β : Bool) :
    D.emb i α β (D.root k) = sg (bit k α β) * rt k (i+offset e k) := by
  rcases finiteI k with rfl|rfl|rfl
  · rw [offset,mul_zero,add_zero];exact D.emb_r i α β
  · rw [offset,mul_one];exact D.emb_s i α β
  · rw [offset,mul_neg_one];exact D.emb_last i α β

def place (z : Grid) := Complex.ofRealHom.comp (D.emb z.1 z.2.1 z.2.2)

theorem place_inj : Function.Injective D.place := by
  rintro ⟨i,α,β⟩ ⟨j,γ,δ⟩ h
  have q (z : K) : D.emb i α β z = D.emb j γ δ z :=
    Complex.ofReal_injective (RingHom.congr_fun h z)
  have ht := q D.t
  rw [emb_t,emb_t] at ht
  obtain rfl := base_inj ht
  have hr := q D.r
  rw [emb_r,emb_r] at hr
  obtain rfl := sign_cancel hr
  have hs := q D.s
  rw [emb_s,emb_s] at hs
  obtain rfl := sign_cancel hs
  rfl

theorem all_places : Function.Bijective D.place := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨D.place_inj, by rw [NumberField.Embeddings.card,D.dim];decide⟩

def order : Grid ≃ (K →+* ℂ) := Equiv.ofBijective D.place D.all_places

include D in
theorem real : NumberField.IsTotallyReal K := by
  constructor
  intro v
  rw [← InfinitePlace.mk_embedding v]
  obtain ⟨z,hz⟩ := D.all_places.2 v.embedding
  rw [← hz, InfinitePlace.isReal_mk_iff,ComplexEmbedding.isReal_iff]
  apply RingHom.ext
  intro x
  rw [ComplexEmbedding.conjugate_coe_eq]
  exact Complex.conj_ofReal _

end Model
end Twin
