module

public import Twin.Base

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/
@[expose] public noncomputable section
namespace Twin
abbrev J := Fin 11
abbrev Nine := Fin 9
abbrev Triple := ℤ × ℤ × ℤ

def coeff (j : Nine) : Triple × Triple :=
  match j.val with
  | 0 => ((2378, 3372, -4236), (172, 256, -316))
  | 1 => ((73390, -18132, -32664), (8664, -2140, -3856))
  | 2 => ((788, 1224, -312), (34, -2, -68))
  | 3 => ((451, 1238, 498), (5, 15, 8))
  | 4 => ((6164, 8836, -11044), (150, 214, -268))
  | 5 => ((59181, -14614, -26338), (2247, -555, -1000))
  | 6 => ((209266, 89088, -206016), (3928, 1000, -3328))
  | 7 => ((2469635884, -5080494108, -3579703392), (97334002, 9651846, -24625352))
  | _ => ((2945950585336, 8255867178024, 3674371304448), (22193396010, 62217327478, 27692919564))

def block (j : Nine) : I := ((j.val / 3 : ℕ) : I)

def offset (e : Bool) (k : I) := side e * k

def label (k : I) : ℕ := if k = 0 then 3 else if k = 1 then 29 else 87
def digit (m : ℕ) (j : J) : Bool := m.testBit (10-j.val)

def mix (e : Bool) (i : J) : List J :=
  match e, i.val with
  | true, 0 => [1, 2, 3, 4, 6, 7, 9]
  | true, 1 => [2]
  | true, 2 => [1, 3, 5, 6, 7, 9, 10]
  | true, 3 => [1, 2, 3, 6, 7, 8, 9]
  | true, 4 => [1, 2, 3, 4, 5, 6, 8]
  | true, 5 => [0, 1, 2, 3, 10]
  | true, 6 => [1, 2, 3, 8]
  | true, 7 => [0, 1, 3, 5, 7, 8, 9]
  | true, 8 => [2, 3, 4, 5, 9]
  | true, 9 => [1, 3, 6, 7, 9]
  | true, _ => [0, 3, 7, 8, 9]
  | false, 0 => [0, 1, 2, 3, 6, 8, 10]
  | false, 1 => [0, 1, 2, 3, 4, 5, 7, 9, 10]
  | false, 2 => [0, 1, 2, 3, 4, 6, 8, 10]
  | false, 3 => [2, 6, 8]
  | false, 4 => [6, 7, 8, 9]
  | false, 5 => [1, 2, 8, 10]
  | false, 6 => [1, 2, 3, 4, 8, 9]
  | false, 7 => [2, 5, 6, 8, 9, 10]
  | false, 8 => [1, 2, 5, 6, 7, 9]
  | false, 9 => [2, 6, 7, 8, 10]
  | false, _ => [2, 3, 5, 8]

def parity (m : ℕ) : List J → Bool
  | [] => false
  | i::s => (digit m i) ^^ (parity m s)

section
variable {R : Type*} [CommRing R]
def zAt (P : Triple) (t : R) : R := P.1 + (P.2.1 : R)*t + (P.2.2 : R)*t^2
def rad (k : I) (r s d : R) := if k=0 then r else if k=1 then s else d

def lin (j : Nine) (t r : R) : R := zAt (coeff j).1 t + zAt (coeff j).2 t*r

def num (e : Bool) (t r s d : R) : J → R
  | ⟨0,_⟩ => 2*t
  | ⟨1,_⟩ => 2*turn t
  | ⟨j+2,h⟩ =>
    let k := block ⟨j,by omega⟩
    lin ⟨j,by omega⟩ (rot (offset e k) t) (rad k r s d)

@[simp] theorem map_num {S : Type*} [CommRing S] (f : R →+* S) (e : Bool)
    (t r s d : R) (j : J) :
    f (num e t r s d j) = num e (f t) (f r) (f s) (f d) j := by
  obtain ⟨j,h⟩ := j
  match j with
  | 0 | 1 | _+2 =>
    simp [num,lin,zAt,rad,apply_ite f,map_ofNat]

theorem norm_id {t : R} (ht : cubic t = 0) (j : Nine) :
  zAt (coeff j).1 t ^2 - zAt (coeff j).2 t ^2*((label (block j):R)*a t) = 4 ∨
  zAt (coeff j).1 t ^2 - zAt (coeff j).2 t ^2*((label (block j):R)*a t) = -4 := by
  unfold cubic at ht
  fin_cases j
  · left
    change zAt (2378, 3372, -4236) t ^2 - zAt (172, 256, -316) t ^2 * ((3 : ℕ) * a t) = 4
    norm_num [zAt]
    unfold a b turn
    linear_combination (-299568*t^7 - 1312032*t^6 - 253488*t^5 - 1038096*t^4 - 1967136*t^3 + 12023232*t^2 - 1404432*t - 3524832) * ht
  · left
    change zAt (73390, -18132, -32664) t ^2 - zAt (8664, -2140, -3856) t ^2 * ((3 : ℕ) * a t) = 4
    norm_num [zAt]
    unfold a b turn
    linear_combination (-44606208*t^7 - 317148288*t^6 - 601023024*t^5 - 339049440*t^4 - 560714448*t^3 + 788951280*t^2 + 3107081520*t + 18580416) * ht
  · left
    change zAt (788, 1224, -312) t ^2 - zAt (34, -2, -68) t ^2 * ((3 : ℕ) * a t) = 4
    norm_num [zAt]
    unfold a b turn
    linear_combination (-13872*t^7 - 84048*t^6 - 143628*t^5 - 244464*t^4 - 463824*t^3 - 121044*t^2 - 814848*t - 537708) * ht
  · right
    change zAt (451, 1238, 498) t ^2 - zAt (5, 15, 8) t ^2 * ((29 : ℕ) * a t) = -4
    norm_num [zAt]
    unfold a b turn
    linear_combination (-1856*t^7 - 18096*t^6 - 71021*t^5 - 176668*t^4 - 364008*t^3 - 606883*t^2 - 630116*t - 186005) * ht
  · right
    change zAt (6164, 8836, -11044) t ^2 - zAt (150, 214, -268) t ^2 * ((29 : ℕ) * a t) = -4
    norm_num [zAt]
    unfold a b turn
    linear_combination (-2082896*t^7 - 9170960*t^6 - 1949844*t^5 - 7156736*t^4 - 13841584*t^3 + 83400868*t^2 - 10442208*t - 22334900) * ht
  · left
    change zAt (59181, -14614, -26338) t ^2 - zAt (2247, -555, -1000) t ^2 * ((29 : ℕ) * a t) = 4
    norm_num [zAt]
    unfold a b turn
    linear_combination (-29000000*t^7 - 206190000*t^6 - 390746725*t^5 - 220399420*t^4 - 364479656*t^3 + 512987989*t^2 + 2020258588*t + 11719507) * ht
  · left
    change zAt (209266, 89088, -206016) t ^2 - zAt (3928, 1000, -3328) t ^2 * ((87 : ℕ) * a t) = 4
    norm_num [zAt]
    unfold a b turn
    linear_combination (-963575808*t^7 - 5202382848*t^6 - 4937307072*t^5 - 3350354688*t^4 - 9494731776*t^3 + 32662428096*t^2 + 21062140416*t - 11576122560) * ht
  · left
    change zAt (2469635884, -5080494108, -3579703392) t ^2 - zAt (97334002, 9651846, -24625352) t ^2 * ((87 : ℕ) * a t) = 4
    norm_num [zAt]
    unfold a b turn
    linear_combination (-52757492617779648*t^7 - 275188617401914080*t^6 + 76758680200389924*t^5 + 1531751019318790800*t^4 + 1376088647068155168*t^3 + 2963540742072670716*t^2 + 13191479095807247808*t + 13682418390321114900) * ht
  · left
    change zAt (2945950585336, 8255867178024, 3674371304448) t ^2 - zAt (22193396010, 62217327478, 27692919564) t ^2 * ((87 : ℕ) * a t) = 4
    norm_num [zAt]
    unfold a b turn
    linear_combination (-66720108076101133658352*t^7 - 700119071944949172399120*t^6 - 2976428755633980622955388*t^5 - 7734908898331116619121712*t^4 - 16129636839989753338441488*t^3 - 27864973863566212857642084*t^2 - 26976178925092594272732864*t - 7650187077599964993064092) * ht
end

def Fits (e : Bool) (i : J) (p : ℕ) (x y z d : ZMod p) (m : ℕ) : Prop :=
  cubic x = 0 ∧ 3*x^2+2*x-2 ≠ 0 ∧
  y^2 = u x ∧ 2*y ≠ 0 ∧ z^2 = v e x ∧ 2*z ≠ 0 ∧
  y*z = shared e x * d ∧ shared e x ≠ 0 ∧
  (2 : ZMod p)^(p/2) ≠ 0 ∧ (-1 : ZMod p)^(p/2) = 1 ∧ (-1 : ZMod p) ≠ 1 ∧
  (∀ j : J, (num e x y z d j)^(p/2) = (2 : ZMod p)^(p/2) * (if digit m j then -1 else 1)) ∧
  ∀ j : J, parity m (mix e j) = decide (i = j)

instance decFits (e : Bool) (i : J) (p : ℕ) (x y z d : ZMod p) (m : ℕ) :
    Decidable (Fits e i p x y z d m) := by
  unfold Fits
  infer_instance
end Twin
