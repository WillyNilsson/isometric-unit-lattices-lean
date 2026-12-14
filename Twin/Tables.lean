module

public import Twin.Data
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
Private draft. The mathematical question is due to José Cruz.
-/
namespace Twin
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
def Row (e : Bool) (i : J) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ ∃ (x y z d : ZMod p) (m : ℕ), Fits e i p x y z d m

theorem row0_0 : Row true 0 :=
  ⟨97, by norm_num, 41, 2, 44, 21, 0b11011101011, by decide +kernel⟩
theorem row0_1 : Row true 1 :=
  ⟨113, by norm_num, 9, 23, 39, 91, 0b01111100101, by decide +kernel⟩
theorem row0_2 : Row true 2 :=
  ⟨197, by norm_num, 158, 41, 25, 61, 0b01010111000, by decide +kernel⟩
theorem row0_3 : Row true 3 :=
  ⟨337, by norm_num, 143, 87, 152, 223, 0b10010000110, by decide +kernel⟩
theorem row0_4 : Row true 4 :=
  ⟨421, by norm_num, 116, 198, 96, 295, 0b11010100001, by decide +kernel⟩
theorem row0_5 : Row true 5 :=
  ⟨433, by norm_num, 425, 199, 38, 179, 0b01010111001, by decide +kernel⟩
theorem row0_6 : Row true 6 :=
  ⟨461, by norm_num, 434, 29, 131, 343, 0b10010011010, by decide +kernel⟩
theorem row0_7 : Row true 7 :=
  ⟨617, by norm_num, 346, 154, 43, 235, 0b10000110011, by decide +kernel⟩
theorem row0_8 : Row true 8 :=
  ⟨701, by norm_num, 388, 245, 231, 463, 0b00000001010, by decide +kernel⟩
theorem row0_9 : Row true 9 :=
  ⟨757, by norm_num, 294, 319, 337, 358, 0b11001100100, by decide +kernel⟩
theorem row0_10 : Row true 10 :=
  ⟨797, by norm_num, 100, 261, 292, 491, 0b01010001010, by decide +kernel⟩
theorem row1_0 : Row false 0 :=
  ⟨97, by norm_num, 41, 2, 27, 45, 0b11011010100, by decide +kernel⟩
theorem row1_1 : Row false 1 :=
  ⟨113, by norm_num, 79, 35, 45, 91, 0b11110101101, by decide +kernel⟩
theorem row1_2 : Row false 2 :=
  ⟨197, by norm_num, 95, 51, 25, 22, 0b10101111001, by decide +kernel⟩
theorem row1_3 : Row false 3 :=
  ⟨281, by norm_num, 47, 25, 132, 117, 0b11110001010, by decide +kernel⟩
theorem row1_4 : Row false 4 :=
  ⟨337, by norm_num, 143, 87, 25, 237, 0b10010100010, by decide +kernel⟩
theorem row1_5 : Row false 5 :=
  ⟨421, by norm_num, 116, 198, 161, 53, 0b11010011111, by decide +kernel⟩
theorem row1_6 : Row false 6 :=
  ⟨433, by norm_num, 425, 199, 12, 206, 0b01010010100, by decide +kernel⟩
theorem row1_7 : Row false 7 :=
  ⟨461, by norm_num, 266, 63, 108, 118, 0b01110010010, by decide +kernel⟩
theorem row1_8 : Row false 8 :=
  ⟨617, by norm_num, 16, 67, 62, 235, 0b01000001011, by decide +kernel⟩
theorem row1_9 : Row false 9 :=
  ⟨701, by norm_num, 485, 93, 231, 172, 0b00100001100, by decide +kernel⟩
theorem row1_10 : Row false 10 :=
  ⟨769, by norm_num, 594, 104, 194, 90, 0b11000010100, by decide +kernel⟩
theorem rows (e : Bool) (i : J) : Row e i := by
  cases e
  · fin_cases i
    · exact row1_0
    · exact row1_1
    · exact row1_2
    · exact row1_3
    · exact row1_4
    · exact row1_5
    · exact row1_6
    · exact row1_7
    · exact row1_8
    · exact row1_9
    · exact row1_10
  · fin_cases i
    · exact row0_0
    · exact row0_1
    · exact row0_2
    · exact row0_3
    · exact row0_4
    · exact row0_5
    · exact row0_6
    · exact row0_7
    · exact row0_8
    · exact row0_9
    · exact row0_10
end Twin
