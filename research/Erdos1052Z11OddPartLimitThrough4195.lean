import Erdos1052Z11OddPartBoundsAt2446

namespace OMA.Erdos1052Z11OddPartLimitThrough4195

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)

set_option exponentiation.threshold 5000

/-- The normalized seed has a nonzero remainder throughout this window, and
its complement bounds all odd successor parts by the same cutoff. -/
theorem odd_part_limit_4185_through_4195 {w : ℕ} (hLo : 4185 ≤ w) (hHi : w ≤ 4195) :
    0 < elevenSeed2446 % 2 ^ w ∧ oddPartLimit2446 w ≤ 4 * 10 ^ 26 := by
  have hChecked : ((List.range' 4185 11).all fun a =>
      decide (0 < elevenSeed2446 % 2 ^ a ∧ oddPartLimit2446 a ≤ 4 * 10 ^ 26)) = true := by
    decide +kernel
  have hMem : w ∈ List.range' 4185 11 :=
    List.mem_range'_1.mpr ⟨hLo, Nat.lt_succ_of_le hHi⟩
  exact of_decide_eq_true (List.all_eq_true.mp hChecked w hMem)

#print axioms odd_part_limit_4185_through_4195

end OMA.Erdos1052Z11OddPartLimitThrough4195
