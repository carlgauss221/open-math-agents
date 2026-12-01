import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11OddPartBoundsAt2458And2558

set_option exponentiation.threshold 5000

def elevenSeed2458 : ℕ := (1 + 11 ^ 2458) / 122

def oddPartLimit2458 (w : ℕ) : ℕ :=
  (2 * elevenSeed2458 / (2 ^ w - elevenSeed2458 % 2 ^ w) + 1) / 2 ^ w

def elevenSeed2558 : ℕ := (1 + 11 ^ 2558) / 122

def oddPartLimit2558 (w : ℕ) : ℕ :=
  (2 * elevenSeed2558 / (2 ^ w - elevenSeed2558 % 2 ^ w) + 1) / 2 ^ w

theorem odd_part_complement_pos_at_2458 (w : ℕ) : 0 < 2 ^ w - elevenSeed2458 % 2 ^ w :=
  Nat.sub_pos_of_lt (Nat.mod_lt elevenSeed2458 (Nat.pow_pos (by decide)))

theorem odd_part_complement_pos_at_2558 (w : ℕ) : 0 < 2 ^ w - elevenSeed2558 % 2 ^ w :=
  Nat.sub_pos_of_lt (Nat.mod_lt elevenSeed2558 (Nat.pow_pos (by decide)))

/-- The exact residues give a uniform odd-part bound at exponent 2458. -/
theorem odd_part_limit_at_2458 {w : ℕ} (hLo : 4217 ≤ w) (hHi : w ≤ 4250) :
    0 < elevenSeed2458 % 2 ^ w ∧ oddPartLimit2458 w ≤ 11812700755819020504 := by
  have hChecked : ((List.range' 4217 34).all fun a =>
      decide (0 < elevenSeed2458 % 2 ^ a ∧ oddPartLimit2458 a ≤ 11812700755819020504)) = true := by
    decide +kernel
  have hMem : w ∈ List.range' 4217 34 :=
    List.mem_range'_1.mpr ⟨hLo, Nat.lt_succ_of_le hHi⟩
  exact of_decide_eq_true (List.all_eq_true.mp hChecked w hMem)

/-- The exact residues give a uniform odd-part bound at exponent 2558. -/
theorem odd_part_limit_at_2558 {w : ℕ} (hLo : 4390 ≤ w) (hHi : w ≤ 4424) :
    0 < elevenSeed2558 % 2 ^ w ∧ oddPartLimit2558 w ≤ 13357854817972629409 := by
  have hChecked : ((List.range' 4390 35).all fun a =>
      decide (0 < elevenSeed2558 % 2 ^ a ∧ oddPartLimit2558 a ≤ 13357854817972629409)) = true := by
    decide +kernel
  have hMem : w ∈ List.range' 4390 35 :=
    List.mem_range'_1.mpr ⟨hLo, Nat.lt_succ_of_le hHi⟩
  exact of_decide_eq_true (List.all_eq_true.mp hChecked w hMem)

#print axioms odd_part_limit_at_2458
#print axioms odd_part_limit_at_2558
#print axioms odd_part_complement_pos_at_2458
#print axioms odd_part_complement_pos_at_2558

end OMA.Erdos1052Z11OddPartBoundsAt2458And2558
