import Erdos1052Z11PairCoreSuccessorData2446
import Erdos1052Z11OddPartBoundsAt2446

namespace OMA.Erdos1052Z11PairCoreOddPartLimit4164

open OMA.Erdos1052Z11PairCoreSuccessorData2446 (pairCoreExteriorLimit2446)
open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)

set_option exponentiation.threshold 5000

/-- The complement bound is within the common catalogue in both cases. -/
theorem odd_part_limit_4164_through_4165 {w : ℕ} (hLo : 4164 ≤ w) (hHi : w ≤ 4165) :
    0 < elevenSeed2446 % 2 ^ w ∧ oddPartLimit2446 w ≤ pairCoreExteriorLimit2446 := by
  have hChecked : ((List.range' 4164 2).all fun a =>
      decide (0 < elevenSeed2446 % 2 ^ a ∧ oddPartLimit2446 a ≤ pairCoreExteriorLimit2446)) = true := by
    decide +kernel
  have hMem : w ∈ List.range' 4164 2 :=
    List.mem_range'_1.mpr ⟨hLo, Nat.lt_succ_of_le hHi⟩
  exact of_decide_eq_true (List.all_eq_true.mp hChecked w hMem)

#print axioms odd_part_limit_4164_through_4165

end OMA.Erdos1052Z11PairCoreOddPartLimit4164
