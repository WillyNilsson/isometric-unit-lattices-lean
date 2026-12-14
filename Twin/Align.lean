module

public import Twin.Arch

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/

@[expose] public noncomputable section
namespace Twin

abbrev Vec := Grid → ℝ

def coord {A B : Type} (e : A ≃ B) : (B → ℝ) ≃ₗ[ℝ] (A → ℝ) where
  toFun x := fun a => x (e a)
  invFun x := fun b => x (e.symm b)
  left_inv x := by funext b; simp
  right_inv x := by funext a; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def energy {A : Type} [Fintype A] (x : A → ℝ) := ∑ i, (x i)^2

theorem coord_energy {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (x : B → ℝ) :
    energy (coord e x) = energy x := e.sum_comp (fun b => (x b)^2)

def four (x : Vec) : Vec := fun ⟨i,α,β⟩ =>
  (x (i,false,false) + sg α*x (i,true,false) + sg β*x (i,false,true) +
   sg α*sg β*x (i,true,true))/2

theorem again (x : Vec) : four (four x) = x := by
  funext ⟨i,α,β⟩
  cases α <;> cases β <;> simp only [four,sg_zero,sg_one] <;> ring

def had : Vec ≃ₗ[ℝ] Vec where
  toFun := four
  invFun := four
  left_inv := again
  right_inv := again
  map_add' x y := by
    funext ⟨i,α,β⟩
    simp only [four,Pi.add_apply]
    ring
  map_smul' c x := by
    funext ⟨i,α,β⟩
    simp [four,smul_eq_mul]
    ring

theorem four_energy (x : Vec) : energy (four x) = energy x := by
  unfold energy
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := fun z => (x z)^2)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,four,sg_zero,sg_one]
  ring

def slide (e : Bool) (α β : Bool) : I :=
  if α then (if β then -side e else 0) else (if β then side e else 0)

def perm (e : Bool) : Grid ≃ Grid where
  toFun z := (z.1 - slide e z.2.1 z.2.2,z.2)
  invFun z := (z.1 + slide e z.2.1 z.2.2,z.2)
  left_inv z := by simp
  right_inv z := by simp

def align (e : Bool) : Vec ≃ₗ[ℝ] Vec := had.trans (coord (perm e))

theorem align_eq (e : Bool) (x : Vec) (i : I) (α β : Bool) :
    align e x (i,α,β) = four x (i-slide e α β,α,β) := rfl
theorem align_energy (e : Bool) (x : Vec) : energy (align e x) = energy x :=
  (coord_energy (perm e) (four x)).trans (four_energy x)

def same (v : I → ℝ) : Vec := fun z => v z.1
def stripe (e : Bool) (k : I) (v : I → ℝ) : Vec := fun ⟨i,α,β⟩ =>
  sg (bit k α β) * v (i + offset e k)

theorem align_same (e f : Bool) (v : I → ℝ) :
    align e (same v) = align f (same v) := by
  funext ⟨i,α,β⟩
  rw [align_eq,align_eq]
  cases α <;> cases β <;> simp [same,four,slide]

theorem align_stripe (e f : Bool) (k : I) (v : I → ℝ) :
    align e (stripe e k v) = align f (stripe f k v) := by
  funext ⟨i,α,β⟩
  rw [align_eq,align_eq]
  rcases finiteI k with rfl|rfl|rfl <;> cases α <;> cases β <;>
    simp [four,stripe,slide,offset,bit,show (-1:I) ≠ 1 by decide]

def double (k : I) (x : Vec) (i : I) (a : Bool) : ℝ :=
  if k=0 then x (i,a,false)+x (i,a,true)
  else if k=1 then x (i,false,a)+x (i,true,a)
  else x (i,false,a)+x (i,true,!a)

def core (x : Vec) : I → ℝ := fun i =>
  double 0 x i false + double 0 x i true

def rel (e : Bool) (k : I) (x : Vec) : I → ℝ := fun i =>
  double k x (i-offset e k) false - double k x (i-offset e k) true

theorem fourfold (e : Bool) (x : Vec) :
    (4:ℝ) • x = same (core x) + stripe e 0 (rel e 0 x) +
      stripe e 1 (rel e 1 x) + stripe e (-1) (rel e (-1) x) := by
  funext ⟨i,α,β⟩
  cases α <;> cases β <;>
    simp [same,core,double,rel,stripe,bit,show (-1:I) ≠ 1 by decide] <;> ring

end Twin
