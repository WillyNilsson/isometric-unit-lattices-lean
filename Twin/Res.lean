module

public import Twin.Base
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/
@[expose] public noncomputable section
namespace Twin.Res
open Polynomial
open scoped PadicInt

variable {p : ℕ} [Fact p.Prime]

abbrev inc (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
abbrev red (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ZMod p := PadicInt.toZMod

theorem small (x : ℤ_[p]) : red p x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits]

theorem hensel (F : ℤ_[p][X]) (x : ℤ_[p]) (hu : red p (aeval x F) = 0)
    (hd : red p (aeval x F.derivative) ≠ 0) :
    ∃ t : ℤ_[p], aeval t F = 0 ∧ red p t = red p x := by
  have h1 : ‖aeval x F.derivative‖ = 1 :=
    (PadicInt.norm_le_one _).antisymm (not_lt.mp (mt (small _).mpr hd))
  obtain ⟨t,ht,htx,_⟩ := hensels_lemma (F := F) (a := x)
    (by rw [h1,one_pow]; exact (small _).mp hu)
  rw [h1] at htx
  exact ⟨t,ht,sub_eq_zero.mp (by rw [← map_sub]; exact (small _).mpr htx)⟩

theorem root (x : ZMod p) (h : cubic x = 0) (hd : 3*x^2+2*x-2 ≠ 0) :
    ∃ t : ℤ_[p], cubic t = 0 ∧ red p t = x := by
  have he (z : ℤ_[p]) : aeval z (cp ℤ_[p]) = cubic z := by simp [cp,cubic]
  have hd' (z : ℤ_[p]) : aeval z (cp ℤ_[p]).derivative = 3*z^2+2*z-2 := by
    norm_num [cp,derivative_mul,derivative_pow]
  have hx : red p (x.val : ℤ_[p]) = x := by rw [map_natCast,ZMod.natCast_zmod_val]
  obtain ⟨t,ht,hx'⟩ := hensel (cp ℤ_[p]) (x.val : ℤ_[p])
    (by rw [he,map_cubic,hx,h])
    (by rw [hd']; simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat,hx] using hd)
  exact ⟨t,(he t).symm.trans ht,hx'.trans hx⟩

theorem radical (a : ℤ_[p]) (r : ZMod p) (h : r^2 = red p a) (hd : 2*r ≠ 0) :
    ∃ y : ℤ_[p], y^2 = a ∧ red p y = r := by
  let F : ℤ_[p][X] := X^2 - C a
  have he (z : ℤ_[p]) : aeval z F = z^2 - a := by simp [F]
  have hd' (z : ℤ_[p]) : aeval z F.derivative = 2*z := by
    norm_num [F,derivative_pow]
  have hr : red p (r.val : ℤ_[p]) = r := by rw [map_natCast,ZMod.natCast_zmod_val]
  obtain ⟨t,ht,hr'⟩ := hensel F (r.val : ℤ_[p])
    (by rw [he,map_sub,map_pow,hr,h,sub_self])
    (by rw [hd',map_mul,map_ofNat,hr]; exact hd)
  exact ⟨t,sub_eq_zero.mp ((he t).symm.trans ht),hr'.trans hr⟩

theorem descSquare {a : ℤ_[p]} {z : ℚ_[p]} (h : z^2 = inc p a) :
    IsSquare (red p a) := by
  have hz : ‖z‖ ≤ 1 := by
    have H := PadicInt.norm_le_one a
    change ‖inc p a‖ ≤ 1 at H
    rw [← h,norm_pow] at H
    nlinarith
  let y : ℤ_[p] := ⟨z,hz⟩
  have ha : a = y*y := by
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [map_mul]
    exact (by simpa only [sq] using h.symm : inc p a = z*z)
  exact ⟨red p y, by rw [ha,map_mul]⟩

theorem noSquare {a : ℤ_[p]} (ha : red p a ≠ 0) (h : (red p a)^(p/2) ≠ 1)
    (z : ℚ_[p]) : z^2 ≠ inc p a := fun hz =>
  h ((ZMod.euler_criterion p ha).mp (descSquare hz))

end Twin.Res
