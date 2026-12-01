import Erdos1052Z11NearSixPrefixWeightNumeric
import Erdos1052Z11NearHeavyPrefixHeadsAt2446

namespace OMA.Erdos1052Z11NearSixPrefixWeight

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearSixCatalogData (nearFivePrimeList nearSixPrimeList)
open OMA.Erdos1052Z11NearPrefixRankWeightBounds (near_five_weight_le_89 near_six_weight_le_89)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
  (nearHeadWeight nearHighHeadKeys nearHighHeadRows near_high_head_mem near_high_head_key_mem)

/-- The close prime and the first six following exteriors have total binary successor weight at most 285. -/
theorem near_prefix_through_six_weight_le_285 {b c p q r s t u : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hpList : p ∈ nearMinimumCandidates b c) (hqList : q ∈ nearSecondCandidates b c p)
    (hrList : r ∈ nearThirdCandidates b c p q) (hsList : s ∈ nearFourthCandidates b c p q r)
    (htMem : t ∈ nearFivePrimeList) (huMem : u ∈ nearSixPrimeList)
    (hst : s < t) (htu : t < u)
    (htLo : lowerThreshold (nearPrefixProducts b c [p,q,r,s]) < t)
    (htRel : t < 80 * lowerThreshold (nearPrefixProducts b c [p,q,r,s]) + 1)
    (huRel : u < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r,s,t])) :
    nearHeadWeight c p q r s + padicValNat 2 (t + 1) + padicValNat 2 (u + 1) ≤ 285 := by
  by_cases hHead : 108 ≤ nearHeadWeight c p q r s
  · have hRow := near_high_head_mem hb hc hpList hqList hrList hsList hHead
    have hCheck := List.all_eq_true.mp (near_six_prefix_heads_checked hb hc (near_high_head_key_mem hRow))
      (p,q,r,s) hRow
    exact near_six_weight_of_head_check hb hc hCheck htMem huMem hst htu htLo htRel huRel
  · have htWeight := near_five_weight_le_89 htMem
    have huWeight := near_six_weight_le_89 huMem
    omega

#print axioms near_prefix_through_six_weight_le_285

end OMA.Erdos1052Z11NearSixPrefixWeight
