import Erdos1052Z11FourCoreSuccessorData2446
import Erdos1052Z11OddPartBoundsAt2446

namespace OMA.Erdos1052Z11FourCoreOddPartLimit4166

open OMA.Erdos1052Z11FourCoreSuccessorData2446 (fourCoreExteriorLimit2446)
open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)

set_option exponentiation.threshold 5000

/-- The complement bound is within the common catalogue in all three cases. -/
theorem odd_part_limit_4166_through_4168 {w : ℕ} (hLo : 4166 ≤ w) (hHi : w ≤ 4168) :
    0 < elevenSeed2446 % 2 ^ w ∧ oddPartLimit2446 w ≤ fourCoreExteriorLimit2446 := by
  have hChecked : ((List.range' 4166 3).all fun a =>
      decide (0 < elevenSeed2446 % 2 ^ a ∧ oddPartLimit2446 a ≤ fourCoreExteriorLimit2446)) = true := by
    decide +kernel
  have hMem : w ∈ List.range' 4166 3 :=
    List.mem_range'_1.mpr ⟨hLo, Nat.lt_succ_of_le hHi⟩
  exact of_decide_eq_true (List.all_eq_true.mp hChecked w hMem)

#print axioms odd_part_limit_4166_through_4168

end OMA.Erdos1052Z11FourCoreOddPartLimit4166
