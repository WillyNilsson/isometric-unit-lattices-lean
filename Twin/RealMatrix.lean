module

public import Twin.RationalMatrix
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Twin.Explicit

open Matrix

def realMatrix : Matrix Coordinates Coordinates ℝ :=
  fun x y => (rationalMatrix x y : ℝ)

theorem realMatrix_quarters (x y : Coordinates) :
    realMatrix x y = (integralNumerator x y : ℝ) / 4 := by
  change (rationalMatrix x y : ℝ) = _
  exact_mod_cast congrFun (congrFun rationalMatrix_quarters x) y

theorem realMatrix_orthogonal : realMatrix.transpose * realMatrix = 1 := by
  have h := congrArg (Rat.castHom ℝ).mapMatrix rationalMatrix_orthogonal
  rw [map_mul, map_one] at h
  exact h

theorem realMatrix_cube : realMatrix ^ 3 = 1 := by
  change ((Rat.castHom ℝ).mapMatrix rationalMatrix) ^ 3 = 1
  rw [← map_pow, rationalMatrix_cube, map_one]

theorem realMatrix_ne_one : realMatrix ≠ 1 := by
  intro h
  have h' := congrFun (congrFun h (0, false, false)) (0, false, false)
  rw [realMatrix_quarters] at h'
  norm_num [integralNumerator] at h'

theorem realMatrix_order : orderOf realMatrix = 3 :=
  orderOf_eq_prime realMatrix_cube realMatrix_ne_one

theorem realMatrix_ones : realMatrix *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext i
  change (∑ j, (rationalMatrix i j : ℝ) * 1) = 1
  have h := congrFun rationalMatrix_ones i
  change (∑ j, rationalMatrix i j * 1) = 1 at h
  exact_mod_cast h

theorem realMatrix_abs_det : |realMatrix.det| = 1 := by
  have h := congrArg Matrix.det realMatrix_orthogonal
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  apply (sq_eq_sq₀ (abs_nonneg realMatrix.det) zero_le_one).mp
  rw [sq_abs]
  simpa only [pow_two, one_mul] using h

end Twin.Explicit
