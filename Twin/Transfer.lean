module

public import Twin.Arch

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/

@[expose] public noncomputable section
namespace Twin
open NumberField Polynomial
open scoped NumberField

section Equations
variable {R : Type*} [CommRing R]

def center (e : Bool) (k : I) (t A B C D : R) :=
  if k=0 then A^2 + B^2*u t - v e t*(C^2 + D^2*u t)
  else if k=1 then A^2 + C^2*v e t - u t*(B^2 + D^2*v e t)
  else A^2 + D^2*u t*v e t - B^2*u t - C^2*v e t

def oddPart (e : Bool) (k : I) (t A B C D : R) :=
  if k=0 then 2*(A*B-C*D*v e t)
  else if k=1 then 2*(A*C-B*D*u t)
  else 2*(A*D-B*C)*shared e t

variable {S : Type*} [CommRing S]

theorem map_center (m : R →+* S) (e : Bool) (k : I) (t A B C D : R) :
    m (center e k t A B C D) = center e k (m t) (m A) (m B) (m C) (m D) := by
  simp [center, apply_ite m]

theorem map_oddPart (m : R →+* S) (e : Bool) (k : I) (t A B C D : R) :
    m (oddPart e k t A B C D) = oddPart e k (m t) (m A) (m B) (m C) (m D) := by
  simp [oddPart, apply_ite m,map_ofNat]

end Equations

def pairProd (k : I) (x : Bool → Bool → ℝ) (b : Bool) :=
  if k=0 then x b false * x b true
  else if k=1 then x false b * x true b
  else x false b * x true (!b)

def entries (A B C D r s : ℝ) (α β : Bool) :=
  (A+B*(sg α*r))+(C+D*(sg α*r))*(sg β*s)

theorem product_calc (e : Bool) (k i : I) (A B C D : ℝ) (b : Bool) :
    pairProd k (entries A B C D (rt 0 i) (rt 1 (i+side e))) b =
    center e k (base i) A B C D +
    oddPart e k (base i) A B C D * (sg b * rt k (i+offset e k)) := by
  rcases finiteI k with rfl|rfl|rfl
  · simp only [pairProd,ite_true,entries,center,oddPart,sg_zero,sg_one,
      offset,mul_zero,add_zero,← rzero,← rone]
    cases b <;> simp only [sg_zero,sg_one] <;> ring
  · simp only [pairProd,one_ne_zero,ite_false,ite_true,entries,center,oddPart,sg_zero,sg_one,
      offset,mul_one,← rzero,← rone]
    cases b <;> simp only [sg_zero,sg_one] <;> ring
  · simp only [pairProd,neg_ne_zero.mpr one_ne_zero,show (-1:I) ≠ 1 by decide,
      ite_false,entries,center,oddPart,sg_zero,sg_one,sg_not,offset,mul_neg_one,← rzero,← rone]
    cases b
    · rw [sg_zero]
      linear_combination 2*(A*D-B*C) * rprod e i
    · rw [sg_one]
      linear_combination -2*(A*D-B*C) * rprod e i

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {e f : Bool}

namespace Model
variable (D : Model e K) (E : Model f L)

def plain (x : K) (i : I) (α β : Bool) := D.emb i α β x

theorem plain_expr (x : K) (P Q R S : ℚ[X]) (hx :
    x = (aeval D.t P + aeval D.t Q*D.r)+(aeval D.t R + aeval D.t S*D.r)*D.s)
    (i : I) : D.plain x i =
    entries (aeval (base i) P) (aeval (base i) Q)
      (aeval (base i) R) (aeval (base i) S) (rt 0 i) (rt 1 (i+side e)) := by
  funext α β
  simp only [plain,hx,map_add,map_mul,map_qpoly,emb_t,emb_r,emb_s,entries]

def piece (src : Bool) (k : I) (P Q R S : ℚ[X]) (flip : Bool) : L :=
  let t := rot (offset f k - offset src k) E.t
  let A := aeval t P
  let B := aeval t Q
  let C := aeval t R
  let V := aeval t S
  center src k t A B C V + oddPart src k t A B C V *
    (if flip then -E.root k else E.root k)

theorem piece_eval (src : Bool) (k : I) (P Q R S : ℚ[X]) (flip : Bool)
    (i : I) (α β : Bool) :
    E.emb i α β (E.piece src k P Q R S flip) =
    let j := i+offset f k-offset src k
    pairProd k (entries (aeval (base j) P) (aeval (base j) Q)
      (aeval (base j) R) (aeval (base j) S) (rt 0 j) (rt 1 (j+side src)))
      ((bit k α β) ^^ flip) := by
  simp only [piece,map_add,map_mul,map_center,map_oddPart,map_qpoly,map_rot,emb_t,rot_base,
    product_calc,← add_sub_assoc,sub_add_cancel,apply_ite (E.emb i α β),map_neg,emb_root]
  cases flip <;> simp

theorem get_products (x : K) (k : I) (flip : Bool) :
    ∃ y : L, ∀ i α β, E.emb i α β y =
      pairProd k (D.plain x (i+offset f k-offset e k)) (bit k α β ^^ flip) := by
  obtain ⟨P,Q,R,S,hx⟩ := D.expr x
  refine ⟨E.piece e k P Q R S flip,?_⟩
  intro i α β
  rw [E.piece_eval,D.plain_expr x P Q R S hx]

end Model
end Twin
