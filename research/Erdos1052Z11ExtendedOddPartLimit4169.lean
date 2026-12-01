import Erdos1052Z11ExtendedSuccessorData2446
import Erdos1052Z11OddPartBoundsAt2446

namespace OMA.Erdos1052Z11ExtendedOddPartLimit4169

open OMA.Erdos1052Z11ExtendedSuccessorData2446 (extendedExteriorLimit2446)
open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)

set_option exponentiation.threshold 5000

/-- The complement bound is within the common catalogue in all seven cases. -/
theorem odd_part_limit_4169_through_4175 {w : ℕ} (hLo : 4169 ≤ w) (hHi : w ≤ 4175) :
    0 < elevenSeed2446 % 2 ^ w ∧ oddPartLimit2446 w ≤ extendedExteriorLimit2446 := by
  have hChecked : ((List.range' 4169 7).all fun a =>
      decide (0 < elevenSeed2446 % 2 ^ a ∧ oddPartLimit2446 a ≤ extendedExteriorLimit2446)) = true := by
    decide +kernel
  have hMem : w ∈ List.range' 4169 7 :=
    List.mem_range'_1.mpr ⟨hLo, Nat.lt_succ_of_le hHi⟩
  exact of_decide_eq_true (List.all_eq_true.mp hChecked w hMem)

#print axioms odd_part_limit_4169_through_4175

end OMA.Erdos1052Z11ExtendedOddPartLimit4169
