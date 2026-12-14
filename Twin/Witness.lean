module

public import Twin.Good
public import Twin.Tower
public import Twin.Data

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/

@[expose] public noncomputable section
namespace Twin
open NumberField
open scoped NumberField
variable {K : Type} [Field K] [NumberField K] {e : Bool}

theorem shared_ne {t : K} (ht : cubic t = 0) : shared e t ≠ 0 := by
  have hn : b t * b (turn t) * b (turn (turn t)) ≠ 0 := by rw [bprod ht];norm_num
  have h := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1)
  cases e
  · exact h.1
  · exact h.2

omit [NumberField K] in
theorem integral_triple {t : K} (h : IsIntegral ℤ t) (P : Triple) :
    IsIntegral ℤ (zAt P t) := by
  exact ((isIntegral_intCast P.1).add ((isIntegral_intCast P.2.1).mul h)).add
    ((isIntegral_intCast P.2.2).mul (h.pow 2))

namespace Model
variable (D : Model e K)

def last := D.r * D.s / shared e D.t
def root (k : I) := rad k D.r D.s D.last
def witness (i : J) : K := num e D.t D.r D.s D.last i / 2

theorem prod : D.r * D.s = shared e D.t * D.last := by
  rw [last, mul_div_cancel₀ _ (shared_ne D.ht)]
theorem last_sq : D.last ^2 = w e D.t := by
  rw [last,div_pow,mul_pow,D.hr,D.hs,uv D.ht,mul_div_cancel_left₀ _
    (pow_ne_zero _ (shared_ne D.ht))]
theorem root_sq (k : I) :
    D.root k ^2 = (label k : K) * a (rot (offset e k) D.t) := by
  have tr : ∀ i:I, i = 0 ∨ i = 1 ∨ i = -1 := by decide
  rcases tr k with rfl|rfl|rfl
  · change D.r^2 = ((3:ℕ):K) * a (rot (side e*0) D.t)
    simpa [u] using D.hr
  · change D.s^2 = ((29:ℕ):K) * a (rot (side e*1) D.t)
    simpa [v] using D.hs
  · change D.last^2 = ((87:ℕ):K) * a (rot (side e*(-1)) D.t)
    simpa [w] using D.last_sq

theorem relgood (j : Nine) :
    Good (lin j (rot (offset e (block j)) D.t) (D.root (block j))/2) := by
  have h := rot_cubic D.ht (offset e (block j))
  apply Good.half (integral_triple (integral h) (coeff j).1)
  rw [D.root_sq]
  exact norm_id h j

theorem witness_good (i : J) : Good (D.witness i) := by
  obtain ⟨i,h⟩ := i
  match i with
  | 0 =>
    change Good (2*D.t/2)
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:K) ≠ 0)]
    exact Good.base D.ht
  | 1 =>
    change Good (2*turn D.t/2)
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:K) ≠ 0)]
    exact Good.base (turn_cubic D.ht)
  | j+2 => exact D.relgood ⟨j,by omega⟩

def unit (i : J) := (D.witness_good i).put

theorem twice (i : J) :
    2 * ((D.unit i : (𝓞 K)ˣ) : K) = num e D.t D.r D.s D.last i := by
  rw [unit,Good.put_coe,witness,mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0)]

def grouped (j : J) := ((mix e j).map D.unit).prod

end Model
end Twin
