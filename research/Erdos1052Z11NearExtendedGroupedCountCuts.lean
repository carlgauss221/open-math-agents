import Erdos1052Z11NearGroupedCountCuts
import Erdos1052Z11NearExactTwelveExtendedCountCap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExtendedGroupedCountCuts

open scoped BigOperators
open OMA.Erdos1052Z11NearGroupedCountCuts (cutoff_of_grouped_tail_abundance)
open OMA.Erdos1052Z11NearExactTenCountBalance (raw_products_lt_two_of_balance)
open OMA.Erdos1052Z11NearExactTwelveExtendedCountCap (near_count_cap_through_10_pow_37)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private W from Erdos1052Z11Without240283

/-- The larger threshold bound applies when the remaining weights can be grouped. -/
theorem minimum_lt_grouped_count_cutoff_through_10_pow_37 {m e k x : ℕ} {R : ℕ × ℕ} {P D : Finset ℕ}
    (hP : ∀ y ∈ P, y.Prime ∧ y ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ y ∈ P, (y + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ y ∈ P, y)
    (hm : 414 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P) (hkPos : 0 < k) (hkUpper : k ≤ 10)
    (hx : x ∈ P \ D) (hxMin : ∀ y ∈ P \ D, x ≤ y)
    (hDen : 0 < R.2) (hW : (∏ y ∈ D, W y) = (R.1 : ℚ) / R.2)
    (hThreshold : lowerThreshold R ≤ 10 ^ 37)
    (hTail : (∀ y ∈ P \ D, remainingCountCutoff k R ≤ y) →
      (∏ y ∈ P \ D, W y) ≤ W (remainingCountCutoff k R) ^ k) :
    x < remainingCountCutoff k R := by
  have hGap := raw_products_lt_two_of_balance hP E hD hDen hW
  obtain ⟨hL, hCap⟩ := near_count_cap_through_10_pow_37 hDen hGap hThreshold hkPos hkUpper
  exact cutoff_of_grouped_tail_abundance hP E hD ⟨hx, hxMin⟩ hL hm he hW hCap hTail

end OMA.Erdos1052Z11NearExtendedGroupedCountCuts
