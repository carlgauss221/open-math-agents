import Erdos1052Z11SingleNonseedWeightCut2974AtTwenty
import Mathlib.Data.List.Range

namespace OMA.Erdos1052Z11OddPartBounds2974

open OMA.Erdos1052Z11SingleNonseedWeightCut2974AtTwenty (elevenSeed2974)

set_option exponentiation.threshold 11000

def oddPartLimit2974 (w : ℕ) : ℕ :=
  (2 * elevenSeed2974 / (2 ^ w - elevenSeed2974 % 2 ^ w) + 1) / 2 ^ w

/-- Throughout the top weight window, the odd part is strictly below the
floor for exterior primes. -/
theorem odd_part_limit_at_2974 {w : ℕ} (hLo : 5110 ≤ w) (hHi : w ≤ 5142) :
    0 < elevenSeed2974 % 2 ^ w ∧ oddPartLimit2974 w ≤ 25364273089539473406 := by
  have hChecked : ((List.range' 5110 33).all fun a =>
      decide (0 < elevenSeed2974 % 2 ^ a ∧ oddPartLimit2974 a ≤ 25364273089539473406)) = true := by
    decide +kernel
  have hMem : w ∈ List.range' 5110 33 :=
    List.mem_range'_1.mpr ⟨hLo, Nat.lt_succ_of_le hHi⟩
  exact of_decide_eq_true (List.all_eq_true.mp hChecked w hMem)

#print axioms odd_part_limit_at_2974

end OMA.Erdos1052Z11OddPartBounds2974
