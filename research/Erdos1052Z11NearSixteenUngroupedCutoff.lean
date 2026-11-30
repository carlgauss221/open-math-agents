import Erdos1052Z11NearGroupedCountCuts
import Erdos1052Z11AbundanceTailWithFourLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenUngroupedCutoff

open scoped BigOperators
open OMA.Erdos1052Z11NearGroupedCountCuts (minimum_lt_grouped_count_cutoff_at_twelve)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private W weight_one from Erdos1052Z11Without240283
open private weight_product_le_of_floor from Erdos1052Z11AbundanceTailWithFourLarge

/-- A remainder of at most seven primes gives the corresponding count cutoff. -/
theorem near_sixteen_ungrouped_minimum_lt_cutoff {m e z : ℕ}
    {R : ℕ × ℕ} {P D : Finset ℕ}
    (hP : ∀ y ∈ P, y.Prime ∧ y ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ y ∈ P, (y + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ y ∈ P, y)
    (hm : 414 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P) (hCount : (P \ D).card ≤ 7)
    (hz : z ∈ P \ D) (hzMin : ∀ y ∈ P \ D, z ≤ y)
    (hDen : 0 < R.2) (hW : (∏ y ∈ D, W y) = (R.1 : ℚ) / R.2)
    (hThreshold : lowerThreshold R ≤ 10 ^ 37) :
    z < remainingCountCutoff 7 R := by
  refine minimum_lt_grouped_count_cutoff_at_twelve hP E hm he hD (by decide) (by decide)
    hz hzMin hDen hW hThreshold ?_
  intro hFloor
  have hPos : 0 < remainingCountCutoff 7 R := Nat.succ_pos _
  exact (weight_product_le_of_floor hPos hFloor).trans (pow_le_pow_right₀ (weight_one _) hCount)

end OMA.Erdos1052Z11NearSixteenUngroupedCutoff
