import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11OddPartBoundsAt2446

set_option exponentiation.threshold 5000

def elevenSeed2446 : ℕ := (1 + 11 ^ 2446) / 122

def oddPartLimit2446 (w : ℕ) : ℕ :=
  (2 * elevenSeed2446 / (2 ^ w - elevenSeed2446 % 2 ^ w) + 1) / 2 ^ w

/-- The exact residues bound the odd part over the remaining binary
successor valuations at eleven exponent 2446. -/
theorem odd_part_limit_at_2446 {w : ℕ} (hLo : 4196 ≤ w) (hHi : w ≤ 4228) :
    0 < elevenSeed2446 % 2 ^ w ∧ oddPartLimit2446 w ≤ 22644518167181855207 := by
  have hChecked : ((List.range' 4196 33).all fun a =>
      decide (0 < elevenSeed2446 % 2 ^ a ∧ oddPartLimit2446 a ≤ 22644518167181855207)) = true := by
    decide +kernel
  have hMem : w ∈ List.range' 4196 33 :=
    List.mem_range'_1.mpr ⟨hLo, Nat.lt_succ_of_le hHi⟩
  exact of_decide_eq_true (List.all_eq_true.mp hChecked w hMem)

def exceptionalLargeNonseed2446 : ℕ := 2 ^ 4198 * 1331 - 1

#print axioms odd_part_limit_at_2446

end OMA.Erdos1052Z11OddPartBoundsAt2446
