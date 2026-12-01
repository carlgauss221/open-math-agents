import Erdos1052Z11OddPartBoundsAt2446

namespace OMA.Erdos1052Z11ExtendedOddPartLimitAt2446

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)

set_option exponentiation.threshold 5000

/-- The exact complement bound fits the enlarged catalogue in this window. -/
theorem odd_part_limit_4181_through_4184 {w : ℕ} (hLo : 4181 ≤ w) (hHi : w ≤ 4184) :
    0 < elevenSeed2446 % 2 ^ w ∧ oddPartLimit2446 w ≤ 201 * 10 ^ 26 := by
  have hChecked : ((List.range' 4181 4).all fun a =>
      decide (0 < elevenSeed2446 % 2 ^ a ∧ oddPartLimit2446 a ≤ 201 * 10 ^ 26)) = true := by
    decide +kernel
  have hMem : w ∈ List.range' 4181 4 :=
    List.mem_range'_1.mpr ⟨hLo, Nat.lt_succ_of_le hHi⟩
  exact of_decide_eq_true (List.all_eq_true.mp hChecked w hMem)

#print axioms odd_part_limit_4181_through_4184

end OMA.Erdos1052Z11ExtendedOddPartLimitAt2446
