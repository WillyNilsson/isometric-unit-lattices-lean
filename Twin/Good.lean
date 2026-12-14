module

public import Twin.Base
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.Tactic.FieldSimp

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/
@[expose] public noncomputable section
namespace Twin
open NumberField Polynomial
open scoped NumberField
variable {K L : Type*} [Field K] [Field L]

@[mk_iff] structure Good (x : K) : Prop where
  nz : x ≠ 0
  val : IsIntegral ℤ x
  inv : IsIntegral ℤ x⁻¹

variable {x y : K}
namespace Good

theorem pair (h : x*y=1) (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) : Good x := by
  have hn : x ≠ 0 := left_ne_zero_of_mul_eq_one h
  exact ⟨hn,hx,(inv_eq_of_mul_eq_one_right h).symm ▸ hy⟩

theorem mul (hx : Good x) (hy : Good y) : Good (x*y) :=
  ⟨mul_ne_zero hx.nz hy.nz,hx.val.mul hy.val,
    by rw [mul_inv];exact hx.inv.mul hy.inv⟩

theorem inverse (hx : Good x) : Good x⁻¹ :=
  ⟨inv_ne_zero hx.nz,hx.inv,by rw [inv_inv];exact hx.val⟩

theorem div (hx : Good x) (hy : Good y) : Good (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inverse

theorem map_iff (g : K →+* L) : Good (g x) ↔ Good x := by
  have he (z : K) : IsIntegral ℤ (g z) ↔ IsIntegral ℤ z :=
    isIntegral_algHom_iff g.toIntAlgHom g.injective
  simp only [good_iff,← map_inv₀,he,map_ne_zero_iff g g.injective]

theorem map (h : Good x) (g : K →+* L) : Good (g x) := (map_iff g).2 h

def put (hx : Good x) : (𝓞 K)ˣ where
  val := ⟨x,hx.val⟩
  inv := ⟨x⁻¹,hx.inv⟩
  val_inv := RingOfIntegers.ext (mul_inv_cancel₀ hx.nz)
  inv_val := RingOfIntegers.ext (inv_mul_cancel₀ hx.nz)

@[simp] theorem put_coe (hx : Good x) : ((hx.put : (𝓞 K)ˣ) : K) = x := rfl

theorem of_unit (z : (𝓞 K)ˣ) : Good (z : K) :=
  pair (y := ((z⁻¹ : (𝓞 K)ˣ) : K))
     (by rw [← Units.coe_mul,mul_inv_cancel,Units.coe_one]) z.val.2 z.inv.2

theorem base {t : K} (ht : cubic t = 0) : Good t := by
  have hi := integral ht
  have h2 : IsIntegral ℤ (2 : K) := by simpa using (isIntegral_intCast (R := ℤ) (B := K) 2)
  exact pair (y := t^2+t-2) (by unfold cubic at ht; linear_combination ht) hi (((hi.pow 2).add hi).sub h2)

theorem quad {A d : K} (hA : IsIntegral ℤ A) (hd : IsIntegral ℤ d)
    (hx : x^2 - A*x + d = 0) : IsIntegral ℤ x := by
  let R := integralClosure ℤ K
  let a : R := ⟨A,hA⟩
  let c : R := ⟨d,hd⟩
  apply isIntegral_trans (A := R) x
  refine ⟨X^2-C a*X+C c,by monicity!,?_⟩
  rw [eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,eval₂_C]
  exact hx

theorem half [CharZero K] {A C s : K} (hA : IsIntegral ℤ A)
    (h : A^2 - C^2*s^2 = 4 ∨ A^2 - C^2*s^2 = -4) :
    Good ((A+C*s)/2) := by
  set z := (A+C*s)/2 with hz
  rcases h with hp|hm
  · have eq : z^2-A*z+1 = 0 := by rw [hz];linear_combination -hp / 4
    have iz := quad hA (isIntegral_one (R := ℤ)) eq
    exact pair (y := A-z) (by linear_combination -eq) iz (hA.sub iz)
  · have eq : z^2-A*z+(-1) = 0 := by rw [hz];linear_combination -hm / 4
    have iz := quad hA ((isIntegral_one (R := ℤ)).neg) eq
    exact pair (y := z-A) (by linear_combination eq) iz (iz.sub hA)

end Good
end Twin
