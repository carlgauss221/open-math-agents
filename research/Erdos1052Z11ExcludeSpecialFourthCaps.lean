import Erdos1052Z11SpecialFourthRestriction
import Erdos1052Z11PrimePureTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeSpecialFourthCaps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio_nonneg)
open OMA.Erdos1052Z11SpecialFourthPrefixes (specialFourthPrefixes)
open OMA.Erdos1052Z11SpecialFourthWeightedCaps
  (remainingPairs weighted_cap_cases floor_bounds_after_special_fourth)
open OMA.Erdos1052Z11SpecialFourthRestriction (specialFourthAbundanceCap)
open OMA.Erdos1052Z11PrimePureTail (primePureTailBound prime_pure_tail_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg)
open private weight_one from Erdos1052Z11Without240283

private theorem cap_le_of_pure_bound_le {b p q r : ℕ} {U V : ℚ} (hUV : U ≤ V) :
    specialFourthAbundanceCap b p q r U ≤ specialFourthAbundanceCap b p q r V := by
  unfold specialFourthAbundanceCap
  apply mul_le_mul_of_nonneg_left
  · apply mul_le_mul_of_nonneg_left hUV
    exact Finset.prod_nonneg fun v _ =>
      B_nonneg ((by decide : 1 ≤ 2).trans (floor_bounds_after_special_fourth b p q r v).1)
  · exact mul_nonneg (seedRatio_nonneg _ _)
      (Finset.prod_nonneg fun x _ => zero_le_one.trans (weight_one x))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6500000 in
set_option exponentiation.threshold 512 in
private theorem remaining_cap {b p q : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ remainingPairs b) :
    specialFourthAbundanceCap b p q 574669824898593973831
      (primePureTailBound 1149339649797187947662) < 2 := by
  have checked : ∀ b ∈ partners, ∀ pair ∈ remainingPairs b,
      specialFourthAbundanceCap b pair.1 pair.2 574669824898593973831
        (primePureTailBound 1149339649797187947662) < 2 := by
    decide +kernel
  exact checked b hb (p, q) hPair

/-- With the prime-only tail, every prefix admits a strict upper bound. -/
theorem sharp_cap_of_prefix {b p q r : ℕ} (hb : b ∈ partners)
    (hPrefix : (p, q, r) ∈ specialFourthPrefixes b) :
    specialFourthAbundanceCap b p q r (primePureTailBound 1149339649797187947662) < 2 := by
  rcases weighted_cap_cases hb hPrefix with hCoarse | ⟨rfl, hPair⟩
  · exact lt_of_le_of_lt (cap_le_of_pure_bound_le (prime_pure_tail_le 1149339649797187947662)) hCoarse
  · exact remaining_cap hb hPair

end OMA.Erdos1052Z11ExcludeSpecialFourthCaps
