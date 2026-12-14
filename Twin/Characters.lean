module

public import Twin.Local
public import Twin.Witness
public import Twin.Tables
public import Twin.Sat

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/

@[expose] public noncomputable section
namespace Twin.Res
open NumberField
open scoped NumberField PadicInt

variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime] (g : K →+* ℚ_[p])

omit [NumberField K] in
theorem valIntegral (z : 𝓞 K) :
    ∃ a : ℤ_[p], inc p a = g (z:K) := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  have h : IsIntegral ℤ (g (z:K)) :=
    (isIntegral_algHom_iff g.toIntAlgHom g.injective).mpr z.2
  exact h.tower_top

def val (z : 𝓞 K) := (valIntegral g z).choose

omit [NumberField K] in
theorem recovers (z : 𝓞 K) : inc p (val g z) = g (z:K) := (valIntegral g z).choose_spec
theorem inj : Function.Injective (inc p) := IsFractionRing.injective ℤ_[p] ℚ_[p]

def extend : 𝓞 K →+* ℤ_[p] where
  toFun := val g
  map_zero' := by
    apply inj
    rw [recovers,map_zero]
    exact map_zero g
  map_one' := by
    apply inj
    rw [recovers,map_one]
    exact map_one g
  map_add' x y := by
    apply inj
    rw [recovers,map_add,recovers,recovers]
    exact map_add g _ _
  map_mul' x y := by
    apply inj
    rw [recovers,map_mul,recovers,recovers]
    exact map_mul g _ _

def raw : U K →* ZMod p :=
  ((red p).comp (extend g)).toMonoidHom.comp (_root_.Units.coeHom (𝓞 K))

theorem raw_apply (z : U K) : raw g z = red p (val g z.val) := rfl
theorem raw_ne (z : U K) : raw g z ≠ 0 :=
  (Group.isUnit z).map (raw g) |>.ne_zero

def character : U K →* ZMod p where
  toFun z := (raw g z)^(p/2)
  map_one' := by rw [map_one,one_pow]
  map_mul' x y := by rw [map_mul,mul_pow]

theorem square (z : U K) : character g (z^2) = 1 := by
  exact (ZMod.euler_criterion p (raw_ne g (z^2))).mp
    ⟨raw g z,by rw [map_pow,sq]⟩

theorem negOne (h : (-1:ZMod p)^(p/2) = 1) : character g (-1) = 1 := by
  change ((red p) ((extend g) (-1))) ^ (p/2) = 1
  rw [map_neg,map_one,map_neg,map_one,h]

variable {e : Bool} (D : Model e K)

theorem readnum (t r s d : ℤ_[p])
    (ht : g D.t = inc p t) (hr : g D.r = inc p r)
    (hs : g D.s = inc p s) (hd : g D.last = inc p d) (i : J) :
    2 * raw g (D.unit i) = num e (red p t) (red p r) (red p s) (red p d) i := by
  have H := congrArg g (D.twice i)
  rw [map_mul,map_ofNat,map_num,ht,hr,hs,hd] at H
  have hx : 2 * val g (D.unit i).val = num e t r s d i := by
    apply inj
    rw [map_mul,map_ofNat,recovers,map_num]
    exact H
  rw [raw_apply, ← map_num, ← hx,map_mul,map_ofNat]

theorem valLast (t r s : ℤ_[p]) (d : ZMod p)
    (ht : g D.t = inc p t) (hr : g D.r = inc p r)
    (hs : g D.s = inc p s)
    (he : red p r * red p s = shared e (red p t) * d)
    (hn : shared e (red p t) ≠ 0) : ∃ l : ℤ_[p], g D.last = inc p l ∧ red p l = d := by
  have hb : red p (shared e t) ≠ 0 := by rw [map_shared];exact hn
  have hu : IsUnit (shared e t) := by
    rw [PadicInt.isUnit_iff]
    exact (PadicInt.norm_le_one _).antisymm (not_lt.mp (mt (small _).mpr hb))
  obtain ⟨l,hl⟩ := (hu.dvd : shared e t ∣ r*s)
  refine ⟨l,?_,?_⟩
  · have hh : g (shared e D.t) ≠ 0 := (map_ne_zero_iff g g.injective).mpr (shared_ne D.ht)
    apply mul_left_cancel₀ hh
    rw [← map_mul,← D.prod,map_mul,hr,hs,← map_mul,hl,map_mul,map_shared,map_shared,ht]
  · apply mul_left_cancel₀ hn
    rw [← he,← map_mul,hl,map_mul,map_shared]

theorem parity_rule {e : Bool} {D : Model e K} {m : ℕ}
    (h : ∀ j, character g (D.unit j) = if digit m j then -1 else 1) (l : List J) :
    character g ((l.map D.unit).prod) = (if parity m l then -1 else 1) := by
  induction l with
  | nil => simp [parity]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,map_mul,h,ih,parity]
    cases digit m i <;> cases parity m l <;> simp

theorem signals : Signal D.grouped := by
  intro i
  obtain ⟨p,hp,x,y,z,d,m,h⟩ := rows e i
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hx,hdx,hy,hdy,hz,hdz,hm,hne,h2,hneg,h1,hnum,hinv⟩ := h
  obtain ⟨t,r,s,f,ht,hr,hs,ht',hr',hs'⟩ := localMap D x y z hx hdx hy hdy hz hdz
  obtain ⟨l,hl',hl⟩ := valLast f D t r s d ht' hr' hs' (by rw [hr,hs,ht];exact hm)
    (by rw [ht];exact hne)
  refine ⟨p,character f,h1,negOne f hneg,square f,?_⟩
  have test (j : J) : character f (D.unit j) = if digit m j then -1 else 1 := by
    change (raw f (D.unit j))^(p/2) = _
    apply mul_left_cancel₀ h2
    rw [← mul_pow,readnum f D t r s l ht' hr' hs' hl',ht,hr,hs,hl,hnum]
  intro j
  rw [Model.grouped,parity_rule f test,hinv]
  simp

end Twin.Res
