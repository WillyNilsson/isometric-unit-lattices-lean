module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Twin.Base
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.Basic

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/
@[expose] public noncomputable section
namespace Twin
open Polynomial
open QuadraticAlgebra (omega)

theorem map_qpoly {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (g : K →+* L) (x : K) (P : ℚ[X]) :
    g (aeval x P) = aeval (g x) P := (aeval_algHom_apply g.toRatAlgHom x P).symm

structure CubicStage (F : Type) [Field F] [NumberField F] where
  t : F
  ht : cubic t = 0
  dim : Module.finrank ℚ F = 3
  expr : ∀ x : F, ∃ P : ℚ[X], x = aeval t P
  lift : ∀ (T : Type) [Field T] [CharZero T] (x : T), cubic x = 0 →
    ∃ h : F →+* T, h t = x

theorem cubicStage :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), Nonempty (CubicStage F) := by
  let f := cp ℚ
  let : Fact (Irreducible f) := ⟨cp_irr⟩
  let : Module.Finite ℚ (AdjoinRoot f) := cp_monic.finite_adjoinRoot
  let : NumberField (AdjoinRoot f) := NumberField.of_module_finite ℚ (AdjoinRoot f)
  refine ⟨AdjoinRoot f,inferInstance,inferInstance,⟨AdjoinRoot.root f,?_,?_,?_,?_⟩⟩
  · have hh : AdjoinRoot.mk f (X^3 + X^2 - 2*X - 1) = 0 := AdjoinRoot.mk_self
    rw [map_sub,map_sub,map_add,map_pow,map_pow,map_mul,map_ofNat,map_one,
        AdjoinRoot.mk_X] at hh
    exact hh
  · exact (AdjoinRoot.powerBasis' (show f.Monic from cp_monic)).finrank.trans cp_deg
  · intro x
    obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective x
    refine ⟨P,?_⟩
    rw [aeval_def,show algebraMap ℚ (AdjoinRoot f) = AdjoinRoot.of f from
       Subsingleton.elim _ _]
    exact hP.symm.trans (AdjoinRoot.aeval_eq P).symm
  · intro L _ _ x hx
    have hh : f.eval₂ (algebraMap ℚ L) x = 0 := by
      simpa [f,cp,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,cubic,map_ofNat] using hx
    exact ⟨AdjoinRoot.lift _ x hh,AdjoinRoot.lift_root hh⟩

section Step
variable {F : Type} [Field F] [NumberField F]
structure Radical (q : F) (K : Type) [Field K] [NumberField K] where
  j : F →+* K
  r : K
  hr : r^2 = j q
  dim : Module.finrank ℚ K = Module.finrank ℚ F * 2
  expr : ∀ x : K, ∃ a b : F, x = j a + j b * r
  lift : ∀ (L : Type) [Field L] (g : F →+* L) (x : L), x^2 = g q →
    ∃ h : K →+* L, (∀ a, h (j a) = g a) ∧ h r = x

def sendRad {L : Type} [Field L] (q : F) (g : F →+* L) (y : L)
    (hy : y^2 = g q) : QuadraticAlgebra F q 0 →+* L where
  toFun z := g z.re + g z.im * y
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x z := by simp; ring
  map_mul' x z := by
    rcases x with ⟨a,b⟩
    rcases z with ⟨c,d⟩
    simp [QuadraticAlgebra.mk_mul_mk,← hy]
    ring

theorem radicalStage (q : F) (hq : ∀ x, x^2 ≠ q) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Nonempty (Radical q K) := by
  let : Fact (∀ x : F, x ^ 2 ≠ q + 0*x) := ⟨by simpa using hq⟩
  let K := QuadraticAlgebra F q 0
  let : NumberField K := NumberField.of_module_finite F K
  let j : F →+* K := algebraMap F K
  let r : K := omega
  refine ⟨K,inferInstance,inferInstance,⟨j,r,?_,?_,?_,?_⟩⟩
  · rw [sq]
    exact QuadraticAlgebra.omega_mul_omega_eq_mk
  · rw [← Module.finrank_mul_finrank ℚ F K]
    exact congrArg (Module.finrank ℚ F * ·) (QuadraticAlgebra.finrank_eq_two q 0)
  · intro x
    rcases x with ⟨a,b⟩
    refine ⟨a,b,?_⟩
    apply QuadraticAlgebra.ext <;> simp [j,r,K,QuadraticAlgebra.omega]
  · intro L _ g x hx
    refine ⟨sendRad q g x hx,?_,?_⟩
    · intro a
      change g a + g 0 * x = _
      simp
    · change g 0 + g 1 * x = _
      simp
end Step

structure Model (e : Bool) (K : Type) [Field K] [NumberField K] where
  t : K
  r : K
  s : K
  ht : cubic t = 0
  hr : r^2 = u t
  hs : s^2 = v e t
  dim : Module.finrank ℚ K = 12
  expr : ∀ x : K, ∃ A B C D : ℚ[X],
    x = (aeval t A + aeval t B*r) + (aeval t C + aeval t D*r)*s
  lift : ∀ (L : Type) [Field L] [CharZero L] (x y z : L), cubic x = 0 → y^2 = u x →
    z^2 = v e x → ∃ h : K →+* L, h t = x ∧ h r = y ∧ h s = z

theorem assemble {e : Bool} {F E K : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Field K] [NumberField K]
    (A : CubicStage F) (B : Radical (u A.t) E) (C : Radical (v e (B.j A.t)) K) :
    Nonempty (Model e K) := by
  refine ⟨C.j (B.j A.t),C.j B.r,C.r,?_,?_,?_,?_,?_,?_⟩
  · rw [← map_cubic,← map_cubic,A.ht,map_zero,map_zero]
  · rw [← map_pow,B.hr,map_u,map_u]
  · rw [C.hr,map_v]
  · rw [C.dim,B.dim,A.dim]
  · intro x
    obtain ⟨a,b,hx⟩ := C.expr x
    obtain ⟨c,d,rfl⟩ := B.expr a
    obtain ⟨m,n,rfl⟩ := B.expr b
    obtain ⟨P,rfl⟩ := A.expr c
    obtain ⟨Q,rfl⟩ := A.expr d
    obtain ⟨R,rfl⟩ := A.expr m
    obtain ⟨S,rfl⟩ := A.expr n
    exact ⟨P,Q,R,S,by rw [hx];simp only [map_add,map_mul,map_qpoly]⟩
  · intro L _ _ x y z hx hy hz
    obtain ⟨f,hf⟩ := A.lift L x hx
    obtain ⟨g,hg,hgr⟩ := B.lift L f y (by rw [map_u,hf,hy])
    obtain ⟨h,hh,hhs⟩ := C.lift L g z (by rw [map_v,hg,hf,hz])
    exact ⟨h,by rw [hh,hg,hf],by rw [hh,hgr],hhs⟩
end Twin
