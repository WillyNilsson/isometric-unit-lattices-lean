module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The explicit rational isometry on the twelve embedding coordinates

The matrix below is the matrix printed in the manuscript.  The connection
to the full unit lattices is proved using the existing all-unit theorem;
the matrix identities alone are not used as a substitute for saturation.

Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
-/

@[expose] public section
namespace Twin.Explicit

open Matrix
open scoped Kronecker

abbrev CubicIndex := ZMod 3
abbrev Signs := Bool × Bool
abbrev Coordinates := CubicIndex × Signs

def sign (b : Bool) : ℚ := if b then -1 else 1

def A : Matrix Signs Signs ℚ := fun x y => (1 + sign x.1 * sign y.1) / 4
def B : Matrix Signs Signs ℚ := fun x y => sign x.2 * sign y.2 / 4
def C : Matrix Signs Signs ℚ := fun x y =>
  sign x.1 * sign x.2 * sign y.1 * sign y.2 / 4

/-- `(S x) i = x (i+1)`, with cubic-place indices modulo three. -/
def S : Matrix CubicIndex CubicIndex ℚ := fun i j => if j = i + 1 then 1 else 0

/-- The manuscript's `I₃ ⊗ A + S ⊗ B + S² ⊗ C`. -/
def rationalMatrix : Matrix Coordinates Coordinates ℚ :=
  (1 : Matrix CubicIndex CubicIndex ℚ) ⊗ₖ A + S ⊗ₖ B + (S ^ 2) ⊗ₖ C

set_option maxRecDepth 8192 in
theorem rationalMatrix_orthogonal : rationalMatrix.transpose * rationalMatrix = 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem rationalMatrix_cube : rationalMatrix ^ 3 = 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem rationalMatrix_ne_one : rationalMatrix ≠ 1 := by
  decide +kernel

theorem rationalMatrix_order : orderOf rationalMatrix = 3 := by
  exact orderOf_eq_prime rationalMatrix_cube rationalMatrix_ne_one

set_option maxRecDepth 8192 in
theorem rationalMatrix_ones : rationalMatrix *ᵥ (fun _ => 1) = fun _ => 1 := by
  decide +kernel

def integralNumerator : Matrix Coordinates Coordinates ℤ := fun x y =>
  (if y.1 = x.1 then 1 + (if x.2.1 then -1 else 1) * (if y.2.1 then -1 else 1) else 0) +
  (if y.1 = x.1 + 1 then (if x.2.2 then -1 else 1) * (if y.2.2 then -1 else 1) else 0) +
  (if y.1 = x.1 - 1 then
    (if x.2.1 then -1 else 1) * (if x.2.2 then -1 else 1) *
    (if y.2.1 then -1 else 1) * (if y.2.2 then -1 else 1) else 0)

set_option maxRecDepth 8192 in
theorem rationalMatrix_quarters :
    rationalMatrix = fun x y => (integralNumerator x y : ℚ) / 4 := by
  exact @of_decide_eq_true _ (Fintype.decidablePiFintype rationalMatrix _) (by decide +kernel)

end Twin.Explicit
