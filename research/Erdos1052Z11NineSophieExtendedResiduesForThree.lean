import Erdos1052Z11NineSophieLowElevenResidues
import Erdos1052Z11NineSophieSecondWeightResidues
import Erdos1052Z11NineSophieExtendedResiduesForThreeChecks

namespace OMA.Erdos1052Z11NineSophieExtendedResiduesForThree

open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (extendedBinaryCandidates)
open OMA.Erdos1052Z11NineSophieLowElevenResidues (sophie_half_index_avoids_raw_residue)
open OMA.Erdos1052Z11NineSophieSecondWeightResidues (sophie_raw_second_weight_gap)

set_option Elab.async false
set_option maxRecDepth 18000

private theorem lower_exponent_bounds {u : ℕ} (hLo : 4157 ≤ u) (hHi : u < 9823) (hOdd : Odd u) :
    2079 ≤ (u + 1) / 2 ∧ (u + 1) / 2 ≤ 4911 := by
  have hParity := Nat.odd_iff.mp hOdd
  omega

/-- The three-nonseed range avoids the four small Sophie residues. -/
theorem sophie_three_half_index_avoids_raw_residue {u : ℕ} (hIndex : u ∈ extendedBinaryCandidates)
    (hLo : 4157 ≤ u) (hHi : u ≤ 106835) (hOdd : Odd u) (sign : Bool) :
    (((2 : ℕ) ^ ((u + 1) / 2) % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641 ∉
      ([2, 10, 14639, 14631] : List ℕ) := by
  by_cases hUpper : 9823 ≤ u
  · exact sophie_half_index_avoids_raw_residue hIndex hUpper hHi hOdd sign
  · obtain ⟨haLo, haHi⟩ := lower_exponent_bounds hLo (lt_of_not_ge hUpper) hOdd
    exact (sophie_three_lower_raw_gaps haLo haHi sign).1

/-- The same lower endpoint preserves the margin modulo the larger eleven power. -/
theorem sophie_three_raw_second_weight_gap {u : ℕ} (hLo : 4157 ≤ u) (hHi : u ≤ 106835)
    (hOdd : Odd u) (sign : Bool) :
    let M : ℕ := 11 ^ 499
    let r := (((2 : ℕ) ^ ((u + 1) / 2) % M + (if sign then 1 else M - 1)) ^ 2 + 1) % M
    10 ^ 513 < r ∧ r + 10 ^ 513 < M := by
  by_cases hUpper : 9823 ≤ u
  · exact sophie_raw_second_weight_gap hUpper hHi hOdd sign
  · obtain ⟨haLo, haHi⟩ := lower_exponent_bounds hLo (lt_of_not_ge hUpper) hOdd
    exact (sophie_three_lower_raw_gaps haLo haHi sign).2

#print axioms sophie_three_half_index_avoids_raw_residue
#print axioms sophie_three_raw_second_weight_gap

end OMA.Erdos1052Z11NineSophieExtendedResiduesForThree
