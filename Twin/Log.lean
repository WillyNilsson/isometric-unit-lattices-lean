module

public import Twin.Align
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/

@[expose] public noncomputable section
namespace Twin
open NumberField
open scoped NumberField
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {e f : Bool}

namespace Model
variable (D : Model e K) (E : Model f L)
def data (x : K) : Vec := fun ⟨i,α,β⟩ => Real.log (D.emb i α β x)
def profile (x : K) : Vec := align e (D.data x)
def hits (y : Vec) : Prop := ∃ x : K, Good x ∧ D.profile x = y
def covered (z : (𝓞 K)ˣ) : Prop := E.hits (D.profile (z : K))

theorem data_zero {x : K} (h : x=1 ∨ x= -1) : D.data x = 0 := by
  funext ⟨i,α,β⟩
  rcases h with rfl|rfl <;> simp [data,Real.log_neg_eq_log]
theorem zero : D.hits 0 := by
  exact ⟨1,Good.of_unit 1,by rw [profile,D.data_zero (Or.inl rfl),map_zero]⟩

theorem data_mul {x y : K} (hx : Good x) (hy : Good y) :
    D.data (x*y) = D.data x + D.data y := by
  funext ⟨i,α,β⟩
  simp only [data,map_mul,Pi.add_apply]
  exact Real.log_mul (hx.map _).nz (hy.map _).nz

theorem data_inv (x : K) : D.data x⁻¹ = -(D.data x) := by
  funext ⟨i,α,β⟩
  simp only [data,map_inv₀,Real.log_inv,Pi.neg_apply]

theorem data_pow (x : K) : D.data (x ^ 4) = (4:ℝ) • D.data x := by
  funext ⟨i,α,β⟩
  simp [data,Real.log_pow]

theorem add {x y : Vec} (hx : D.hits x) (hy : D.hits y) : D.hits (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a*b,ha.mul hb,by rw [profile,data_mul D ha hb,map_add];rfl⟩

theorem minus {x : Vec} (hx : D.hits x) : D.hits (-x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨a⁻¹,ha.inverse,by rw [profile,data_inv,map_neg];rfl⟩

theorem match_one : D.covered E 1 := by
  unfold covered
  rw [profile,NumberField.Units.coe_one,D.data_zero (Or.inl rfl),map_zero]
  exact E.zero

theorem match_neg : D.covered E (-1) := by
  unfold covered
  rw [profile,NumberField.Units.coe_neg_one,D.data_zero (Or.inr rfl),map_zero]
  exact E.zero

theorem match_mul (x y : (𝓞 K)ˣ) (hx : D.covered E x) (hy : D.covered E y) :
    D.covered E (x*y) := by
  unfold covered
  rw [profile,NumberField.Units.coe_mul,D.data_mul (Good.of_unit x) (Good.of_unit y),map_add]
  exact E.add hx hy

theorem match_inv (x : (𝓞 K)ˣ) (hx : D.covered E x) : D.covered E (x⁻¹) := by
  have h : ((x⁻¹ : (𝓞 K)ˣ) : K) = (x : K)⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← NumberField.Units.coe_mul,mul_inv_cancel,NumberField.Units.coe_one]
  unfold covered
  rw [h,profile,data_inv,map_neg]
  exact E.minus hx

theorem hit_const (g : I → ℝ) (x : L) (hx : Good x)
    (h : E.data x = same g) : E.hits (align e (same g)) :=
  ⟨x,hx,by rw [profile,h,align_same f e]⟩

theorem hit_rel (k : I) (g : I → ℝ) (x : L) (hx : Good x)
    (h : E.data x = stripe f k g) : E.hits (align e (stripe e k g)) :=
  ⟨x,hx,by rw [profile,h,align_stripe f e]⟩

end Model

theorem num_log (A C r : ℝ) (α : Bool)
    (h : A^2 - C^2*r^2 = 4 ∨ A^2 - C^2*r^2 = -4) :
    Real.log ((A+C*(sg α*r))/2) = sg α * Real.log ((A+C*r)/2) := by
  cases α
  · simp
  rw [sg_one,neg_one_mul,neg_one_mul]
  let x := (A+C*r)/2
  let y := (A+C*(-r))/2
  have hxy : x*y = 1 ∨ x*y = -1 := by
    rcases h with hp|hm
    · left;unfold x y;linear_combination hp / 4
    · right;unfold x y;linear_combination hm / 4
  have hz : x*y ≠ 0 := by rcases hxy with ht|ht <;> rw [ht] <;> norm_num
  have hl : Real.log (x*y) = 0 := by
    rcases hxy with ht|ht <;> rw [ht] <;> simp [Real.log_neg_eq_log]
  rw [Real.log_mul (mul_ne_zero_iff.mp hz).1 (mul_ne_zero_iff.mp hz).2] at hl
  change Real.log y = -Real.log x
  linarith

def relValue (j : Nine) (i : I) :=
  Real.log (lin j (base i) (rt (block j) i)/2)

namespace Model
variable (D : Model e K) (E : Model f L)
theorem lin_image (j : Nine) :
    D.data (lin j (rot (offset e (block j)) D.t) (D.root (block j))/2) =
      stripe e (block j) (relValue j) := by
  funext ⟨i,α,β⟩
  simp only [data,lin,zAt,map_div₀,map_add,map_mul,map_intCast,map_ofNat,map_pow,
    map_rot,emb_t,emb_root,rot_base,stripe,relValue]
  apply num_log
  rw [rt_sq]
  exact norm_id (fbase _) j

theorem same_witness (i : J) : D.data (D.witness i) =
    (if h : i.val < 2 then
       same (fun n => Real.log (rot (i.val : I) (base n)))
     else
       let j : Nine := ⟨i.val-2,by omega⟩
       stripe e (block j) (relValue j)) := by
  obtain ⟨i,h⟩ := i
  match i with
  | 0 =>
    rw [dite_eq_left (by simp)]
    change D.data (2*D.t/2) = same _
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:K) ≠ 0)]
    funext ⟨n,α,β⟩
    simp [data,same]
  | 1 =>
    rw [dite_eq_left (by simp)]
    change D.data (2*turn D.t/2) = same _
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:K) ≠ 0)]
    funext ⟨n,α,β⟩
    simp [data,same]
  | j+2 =>
    rw [dite_eq_right (by simp)]
    exact D.lin_image ⟨j,by omega⟩

theorem match_unit (i : J) : D.covered E (D.unit i) := by
  refine ⟨E.witness i,E.witness_good i,?_⟩
  rw [profile,profile,unit,Good.put_coe,D.same_witness,E.same_witness]
  split
  · exact align_same _ _ _
  · exact align_stripe _ _ _ _

theorem match_grouped (j : J) : D.covered E (D.grouped j) := by
  have h (l : List J) : D.covered E ((l.map D.unit).prod) := by
    induction l with
    | nil => exact D.match_one E
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons]
      exact D.match_mul E _ _ (D.match_unit E i) ih
  exact h _

end Model
end Twin
