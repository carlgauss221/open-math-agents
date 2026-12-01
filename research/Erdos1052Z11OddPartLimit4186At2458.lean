import Erdos1052Z11OddPartBoundsAt2458And2558
import Erdos1052Z11PairCoreSuccessorData2446

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2458 oddPartLimit2458)
open OMA.Erdos1052Z11PairCoreSuccessorData2446 (pairCoreExteriorLimit2446)

set_option exponentiation.threshold 5000

/-- Every remaining high weight has a nonzero seed residue and a small enough
complement bound for the common exterior catalogue. -/
theorem odd_part_limit_4186_through_4216 {w : ℕ} (hLo : 4186 ≤ w) (hHi : w ≤ 4216) :
    0 < elevenSeed2458 % 2 ^ w ∧ oddPartLimit2458 w ≤ pairCoreExteriorLimit2446 := by
  have hChecked : ((List.range' 4186 31).all fun a =>
      decide (0 < elevenSeed2458 % 2 ^ a ∧
        oddPartLimit2458 a ≤ 102516590218701708247265623568462455520)) = true := by
    decide +kernel
  have hMem : w ∈ List.range' 4186 31 :=
    List.mem_range'_1.mpr ⟨hLo, Nat.lt_succ_of_le hHi⟩
  obtain ⟨hResidue, hCap⟩ := of_decide_eq_true (List.all_eq_true.mp hChecked w hMem)
  exact ⟨hResidue, hCap.trans (by decide +kernel)⟩

#print axioms odd_part_limit_4186_through_4216

end OMA.Erdos1052Z11TerminalWindowAt2458
