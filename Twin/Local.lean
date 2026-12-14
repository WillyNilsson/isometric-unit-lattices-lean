module

public import Mathlib.Tactic.NormNum.Prime
public import Twin.Res
public import Twin.Tower

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/
@[expose] public noncomputable section
namespace Twin
open Res
open scoped PadicInt

set_option maxHeartbeats 800000
set_option maxRecDepth 3500

local instance prime43 : Fact (Nat.Prime 43) := ⟨by norm_num⟩
local instance prime71 : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance prime97 : Fact (Nat.Prime 97) := ⟨by norm_num⟩
local instance prime113 : Fact (Nat.Prime 113) := ⟨by norm_num⟩

theorem first {F : Type} [Field F] [NumberField F] (A : CubicStage F) :
    ∀ x : F, x^2 ≠ u A.t := by
  obtain ⟨t,ht,htx⟩ := Res.root (8 : ZMod 43) (by decide +kernel) (by decide +kernel)
  obtain ⟨g,hg⟩ := A.lift ℚ_[43] (inc 43 t) (by rw [← map_cubic,ht,map_zero])
  intro x hx
  have hh := congrArg g hx
  rw [map_pow,map_u,hg,← map_u] at hh
  exact noSquare (a := u t)
    (by rw [map_u,htx]; decide +kernel)
    (by rw [map_u,htx]; decide +kernel) (g x) hh

theorem second {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (e : Bool) (A : CubicStage F) (B : Radical (u A.t) E) :
    ∀ x : E, x^2 ≠ v e (B.j A.t) := by
  obtain ⟨t,ht,htx⟩ := Res.root (4 : ZMod 71) (by decide +kernel) (by decide +kernel)
  obtain ⟨r,hr,_⟩ := radical (u t) (2 : ZMod 71)
    (by rw [map_u,htx]; decide +kernel) (by decide +kernel)
  obtain ⟨g,hg⟩ := A.lift ℚ_[71] (inc 71 t) (by rw [← map_cubic,ht,map_zero])
  obtain ⟨m,hm,_⟩ := B.lift ℚ_[71] g (inc 71 r)
    (by rw [map_u,hg,← map_u,← map_pow,hr])
  intro x hx
  have hh := congrArg m hx
  rw [map_pow,map_v,hm,hg,← map_v] at hh
  exact noSquare (a := v e t)
    (by rw [map_v,htx]; cases e <;> decide +kernel)
    (by rw [map_v,htx]; cases e <;> decide +kernel) (m x) hh

theorem fields (e : Bool) : ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Nonempty (Model e K) := by
  obtain ⟨F,_,_,⟨A⟩⟩ := cubicStage
  obtain ⟨E,_,_,⟨B⟩⟩ := radicalStage _ (first A)
  obtain ⟨K,_,_,⟨C⟩⟩ := radicalStage _ (second e A B)
  exact ⟨K,inferInstance,inferInstance,assemble A B C⟩

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem localMap {e : Bool} (D : Model e K) {p : ℕ} [Fact p.Prime] (x y z : ZMod p)
    (h : cubic x = 0) (hd : 3*x^2+2*x-2 ≠ 0)
    (hy : y^2 = u x) (hdy : 2*y ≠ 0) (hz : z^2 = v e x) (hdz : 2*z ≠ 0) :
    ∃ (t r s : ℤ_[p]) (g : K →+* ℚ_[p]),
      red p t = x ∧ red p r = y ∧ red p s = z ∧
      g D.t = inc p t ∧ g D.r = inc p r ∧ g D.s = inc p s := by
  obtain ⟨t,ht,htx⟩ := Res.root x h hd
  obtain ⟨r,hr,hry⟩ := radical (u t) y (by rw [map_u,htx,hy]) hdy
  obtain ⟨s,hs,hsz⟩ := radical (v e t) z (by rw [map_v,htx,hz]) hdz
  obtain ⟨g,hg⟩ := D.lift ℚ_[p] (inc p t) (inc p r) (inc p s)
    (by rw [← map_cubic,ht,map_zero]) (by rw [← map_u,← map_pow,hr])
    (by rw [← map_v,← map_pow,hs])
  exact ⟨t,r,s,g,htx,hry,hsz,hg⟩

theorem noniso (D : Model true K) (E : Model false L) (i : K →+* L) : False := by
  have ht : i D.t = E.t := by
    obtain ⟨t,_,_,g,ht,_,_,hg,_⟩ := localMap E (41 : ZMod 97) 2 27
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have h := congrArg (g.comp i) D.hr
    simp only [map_pow,map_u,RingHom.comp_apply] at h
    rcases alternatives E.ht (x := i D.t) (by rw [← map_cubic,D.ht,map_zero]) with h0|h1|h2
    · exact h0
    · rw [h1,map_turn,hg,← map_turn,← map_u] at h
      exact False.elim (noSquare (a := u (turn t))
        (by rw [map_u,map_turn,ht]; decide +kernel)
        (by rw [map_u,map_turn,ht]; decide +kernel) _ h)
    · rw [h2,map_turn,map_turn,hg,← map_turn,← map_turn,← map_u] at h
      exact False.elim (noSquare (a := u (turn (turn t)))
        (by rw [map_u,map_turn,map_turn,ht]; decide +kernel)
        (by rw [map_u,map_turn,map_turn,ht]; decide +kernel) _ h)
  obtain ⟨t,_,_,g,hx,_,_,hg,_⟩ := localMap E (79 : ZMod 113) 35 45
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h := congrArg (g.comp i) D.hs
  simp only [map_pow,map_v,RingHom.comp_apply,ht,hg] at h
  rw [← map_v] at h
  exact noSquare (a := v true t)
    (by rw [map_v,hx]; decide +kernel)
    (by rw [map_v,hx]; decide +kernel) _ h

end Twin
