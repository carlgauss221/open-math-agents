import Erdos1052Z11ElevenTerminalOddPart

namespace OMA.Erdos1052Z11OddPartBoundsAt2362

open OMA.Erdos1052Z11ElevenTerminalOddPart (complement_eq_of_large_supplier)

set_option exponentiation.threshold 5000

def elevenSeed2362 : ℕ := (1 + 11 ^ 2362) / 122

def oddPartLimit2362 (w : ℕ) : ℕ :=
  (2 * elevenSeed2362 / (2 ^ w - elevenSeed2362 % 2 ^ w) + 1) / 2 ^ w

/-- The exact residues bound the odd part uniformly over the remaining
binary successor valuations. -/
theorem odd_part_limit_at_2362 {w : ℕ} (hLo : 4054 ≤ w) (hHi : w ≤ 4086) :
    0 < elevenSeed2362 % 2 ^ w ∧ oddPartLimit2362 w ≤ 3170173119186403184 := by
  have hChecked : ((List.range' 4054 33).all fun a =>
      decide (0 < elevenSeed2362 % 2 ^ a ∧ oddPartLimit2362 a ≤ 3170173119186403184)) = true := by
    decide +kernel
  have hMem : w ∈ List.range' 4054 33 := List.mem_range'_1.mpr ⟨hLo, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp hChecked w hMem)

def exceptionalLargeNonseed2362 : ℕ := 2 ^ 4057 * 2618044087 - 1

/-- The residue modulo the exceptional candidate forces a complementary
divisor that does not divide the normalized seed. -/
theorem no_terminal_of_exceptional_large_nonseed2362 {y : ℕ}
    (hy : exceptionalLargeNonseed2362 < y)
    (hDvd : exceptionalLargeNonseed2362 ∣ y + 1)
    (hSeed : y ∣ elevenSeed2362) : False := by
  let r := exceptionalLargeNonseed2362
  let Y := elevenSeed2362
  obtain ⟨d, hY⟩ := hSeed
  change Y = y * d at hY
  have hNumeric : 0 < r ∧ 0 < Y % r ∧ Y < r * r ∧ ¬ (r - Y % r) ∣ Y := by
    decide +kernel
  obtain ⟨hPos, hResidue, hSquare, hNotDvd⟩ := hNumeric
  have hComp := complement_eq_of_large_supplier hPos hResidue hSquare hy hDvd hY
  apply hNotDvd
  rw [← hComp, hY]
  exact dvd_mul_left d y

#print axioms odd_part_limit_at_2362
#print axioms no_terminal_of_exceptional_large_nonseed2362

end OMA.Erdos1052Z11OddPartBoundsAt2362
