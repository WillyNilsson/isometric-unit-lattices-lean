module

public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/
@[expose] public noncomputable section
namespace Twin
open Polynomial
abbrev I := ZMod 3

section Base
variable {R : Type*} [CommRing R]

def cubic (x : R) := x^3 + x^2 - 2*x - 1
def turn (x : R) := x^2 - 2
def b (x : R) := (3+x)*(4+x)
def a (x : R) := b x * b (turn x)
def rot (i : I) (x : R) := if i=0 then x else if i=1 then turn x else turn (turn x)

def side (e : Bool) : I := if e then 1 else -1
def u (t : R) := 3 * a t
def v (e : Bool) (t : R) := 29 * a (rot (side e) t)
def w (e : Bool) (t : R) := 87 * a (rot (-side e) t)
def shared (e : Bool) (t : R) := b (if e then turn t else t)

@[simp] theorem rot_zero (x : R) : rot 0 x = x := rfl
@[simp] theorem rot_one (x : R) : rot 1 x = turn x := rfl
@[simp] theorem rot_two (x : R) : rot 2 x = turn (turn x) := rfl
@[simp] theorem rot_neg_one (x : R) : rot (-1) x = turn (turn x) := rfl
theorem turn_cubic {t : R} (ht : cubic t = 0) : cubic (turn t) = 0 := by
  unfold cubic turn at *
  linear_combination (t^3 - t^2 - 2*t + 1) * ht
theorem turn_cycle {t : R} (ht : cubic t = 0) : turn (turn (turn t)) = t := by
  unfold cubic turn at *
  linear_combination (t^5 - t^4 - 5*t^3 + 4*t^2 + 5*t - 2) * ht
theorem rot_cubic {t : R} (ht : cubic t = 0) (i : I) : cubic (rot i t) = 0 := by
  unfold rot
  split
  · exact ht
  split
  · exact turn_cubic ht
  exact turn_cubic (turn_cubic ht)
theorem rot_add {t : R} (ht : cubic t = 0) (i j : I) :
    rot i (rot j t) = rot (i+j) t := by
  have h : ∀ i : I, i=0 ∨ i=1 ∨ i=2 := by decide
  rcases h i with rfl|rfl|rfl <;> rcases h j with rfl|rfl|rfl <;>
    simp [show (1+1:I) = 2 by decide, show (1+2:I) = 0 by decide,
      show (2+1:I) = 0 by decide,show (2+2:I) = 1 by decide,turn_cycle ht]
theorem factor {t : R} (ht : cubic t = 0) (x : R) :
    cubic x = (x-t)*(x-turn t)*(x-turn (turn t)) := by
  unfold cubic turn at *
  linear_combination (t^4 + t^3*(-x-1) - 3*t^2 + t*(x^2+4*x+2)-x^2-2*x+1)*ht
theorem alternatives [IsDomain R] {t x : R} (ht : cubic t = 0) (hx : cubic x = 0) :
    x=t ∨ x=turn t ∨ x=turn (turn t) := by
  simpa only [factor ht x, mul_eq_zero, sub_eq_zero, or_assoc] using hx
theorem bprod {t : R} (ht : cubic t = 0) :
    b t * b (turn t) * b (turn (turn t)) = 533 := by
  unfold cubic turn b at *
  linear_combination (t^11+6*t^10+3*t^9-25*t^8-18*t^7+6*t^6+14*t^5+127*t^4+
    111*t^3-179*t^2-46*t-187)*ht
theorem uv {t : R} (ht : cubic t = 0) (e : Bool) :
    u t * v e t = shared e t ^ 2 * w e t := by
  cases e <;> simp only [u,v,w,a,shared,side,ite_true,Bool.false_eq_true,ite_false,neg_neg,
    rot_one,rot_neg_one,turn_cycle ht] <;> ring

variable {S : Type*} [CommRing S]
@[simp] theorem map_cubic (m : R →+* S) (x : R) : m (cubic x) = cubic (m x) := by
  simp [cubic,map_ofNat]
@[simp] theorem map_turn (m : R →+* S) (x : R) : m (turn x) = turn (m x) := by
  simp [turn,map_ofNat]
@[simp] theorem map_b (m : R →+* S) (x : R) : m (b x) = b (m x) := by
  simp [b,map_ofNat]
@[simp] theorem map_a (m : R →+* S) (x : R) : m (a x) = a (m x) := by
  simp [a]
@[simp] theorem map_rot (m : R →+* S) (i : I) (x : R) : m (rot i x) = rot i (m x) := by
  simp [rot,apply_ite m]
@[simp] theorem map_u (m : R →+* S) (x : R) : m (u x) = u (m x) := by
  simp [u,map_ofNat]
@[simp] theorem map_v (m : R →+* S) (e : Bool) (x : R) : m (v e x) = v e (m x) := by
  simp [v,map_ofNat]
@[simp] theorem map_w (m : R →+* S) (e : Bool) (x : R) : m (w e x) = w e (m x) := by
  simp [w,map_ofNat]
@[simp] theorem map_shared (m : R →+* S) (e : Bool) (x : R) :
    m (shared e x) = shared e (m x) := by
  cases e <;> simp [shared]

def cp (R : Type*) [CommRing R] : R[X] := X^3 + X^2 - 2*X - 1
theorem cp_deg [Nontrivial R] : (cp R).natDegree = 3 := by
  unfold cp
  compute_degree!
theorem cp_monic [Nontrivial R] : (cp R).Monic := by
  unfold cp
  monicity!
theorem integral {t : R} (ht : cubic t = 0) : IsIntegral ℤ t := by
  refine ⟨cp ℤ,cp_monic,?_⟩
  simpa [cp,cubic] using ht
end Base

theorem cp_irr : Irreducible (cp ℚ) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [cp_deg]; decide)
  intro x hx
  have hc : cubic x = 0 := by simpa [Polynomial.IsRoot,cp,cubic] using hx
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (integral hc)
  rw [← hz, ← map_cubic, map_eq_zero_iff _ (RingHom.injective_int _)] at hc
  unfold cubic at hc
  have hu : IsUnit z := isUnit_iff_exists_inv.mpr ⟨z^2+z-2, by linarith⟩
  rcases Int.isUnit_iff.mp hu with rfl|rfl <;> norm_num at hc

end Twin
