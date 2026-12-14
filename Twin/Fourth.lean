module

public import Twin.Log
public import Twin.Transfer
public import Twin.Characters

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/

@[expose] public noncomputable section
namespace Twin.Model

open NumberField
open scoped NumberField
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {e f : Bool} (D : Model e K) (E : Model f L)

theorem pairs_ok {x : K} (hx : Good x) (k i : I) (b : Bool) :
    Good (pairProd k (D.plain x i) b) ∧
    Real.log (pairProd k (D.plain x i) b) = double k (D.data x) i b := by
  unfold pairProd plain double data
  split_ifs <;> exact ⟨(hx.map _).mul (hx.map _),
    Real.log_mul (hx.map _).nz (hx.map _).nz⟩

theorem pair_logs {x : K} (hx : Good x) (k : I) (flip : Bool) :
    ∃ y : L, Good y ∧
      ∀ i α β, E.data y (i,α,β) =
        double k (D.data x) (i+offset f k-offset e k) (bit k α β ^^ flip) := by
  obtain ⟨y,h⟩ := D.get_products E x k flip
  refine ⟨y,?_,?_⟩
  · apply (Good.map_iff (E.emb 0 false false)).mp
    rw [h]
    exact (D.pairs_ok hx _ _ _).1
  · intro i α β
    simp only [data,h]
    exact (D.pairs_ok hx _ _ _).2

theorem common_power {x : K} (hx : Good x) :
    E.hits (align e (same (core (D.data x)))) := by
  obtain ⟨y,hy,h⟩ := D.pair_logs E hx 0 false
  obtain ⟨z,hz,g⟩ := D.pair_logs E hx 0 true
  apply E.hit_const _ (y*z) (hy.mul hz)
  rw [E.data_mul hy hz]
  funext ⟨i,α,β⟩
  rw [Pi.add_apply,h,g]
  cases α <;> simp [same,core,bit,offset,add_comm]

theorem relative_power {x : K} (hx : Good x) (k : I) :
    E.hits (align e (stripe e k (rel e k (D.data x)))) := by
  obtain ⟨y,hy,h⟩ := D.pair_logs E hx k false
  obtain ⟨z,hz,g⟩ := D.pair_logs E hx k true
  apply E.hit_rel _ _ (y*z⁻¹) (hy.mul hz.inverse)
  rw [E.data_mul hy hz.inverse,E.data_inv]
  funext ⟨i,α,β⟩
  rw [Pi.add_apply,Pi.neg_apply,h,g]
  simp only [stripe,rel]
  cases bit k α β <;> simp <;> ring

theorem match_fourth (x : U K) : D.covered E (x^4) := by
  have hx := Good.of_unit x
  unfold covered
  rw [profile,NumberField.Units.coe_pow,D.data_pow,fourfold e,map_add,map_add,map_add]
  exact E.add (E.add (E.add (D.common_power E hx) (D.relative_power E hx 0))
    (D.relative_power E hx 1)) (D.relative_power E hx (-1))

theorem all_units (x : U K) : D.covered E x :=
  saturation (D.emb 0 false false) (rank11 D.dim D.real)
    D.grouped (Res.signals D) (D.covered E) (D.match_one E)
    (D.match_neg E) (D.match_mul E) (D.match_inv E)
    (D.match_fourth E) (D.match_grouped E) x

theorem image_eq :
    Set.range (fun x : U K => D.profile (x:K)) =
      Set.range (fun y : U L => E.profile (y:L)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,h⟩ := D.all_units E x
    exact ⟨hy.put,h⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨x,hx,h⟩ := E.all_units D y
    exact ⟨hx.put,h⟩

end Twin.Model
