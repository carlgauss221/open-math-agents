import Erdos1052Z11NearExactTwelveCriticalTail
import Erdos1052Z11NearExactTwelveSeventhCandidateCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveEighthThresholdSupport

open OMA.Erdos1052Z11NearExactTwelveCriticalTail
  (criticalTailCondition threshold_le_of_critical_tail)
open OMA.Erdos1052Z11NearFourthThresholds
  (criticalLower near_fourth_threshold_bounds)
open OMA.Erdos1052Z11NearFifthThresholds (near_fifth_threshold_bounds)
open OMA.Erdos1052Z11NearExactTenSeventhThresholds (scaledCritical)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases (nearExactTwelveSeventhCandidates)
open private extend_gap_of_above_threshold from Erdos1052Z11NearExactTenSeventhThresholds

/-- Evaluate a critical seventh window only when all the preceding choices
are at most their scaled critical values. -/
theorem threshold_after_seven_of_critical_window {b c p q r s t u v : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hu : u ∈ nearExactTwelveSixthCandidates b c p q r s t)
    (hv : v ∈ nearExactTwelveSeventhCandidates b c p q r s t u)
    (hT6 : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28)
    (hWindow :
      let K := 5 * 10 ^ 30
      p ≤ scaledCritical (nearPrefixProducts b c []) K 7 →
      q ≤ scaledCritical (nearPrefixProducts b c [p]) K 6 →
      r ≤ scaledCritical (nearPrefixProducts b c [p,q]) K 5 →
      s ≤ scaledCritical (nearPrefixProducts b c [p,q,r]) K 4 →
      t ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s]) K 3 →
      u ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s,t]) K 2 →
        criticalLower (nearPrefixProducts b c [p,q,r,s,t,u]) K < v) :
    lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) ≤ 5 * 10 ^ 30 := by
  have hpq : p < q := (Finset.mem_filter.mp hq).2.1
  have hqr : q < r := (Finset.mem_filter.mp hr).2.1
  have hrs : r < s := (Finset.mem_filter.mp hs).2.1
  have hst : s < t := (Finset.mem_filter.mp ht).2.1
  have htu : t < u := (Finset.mem_filter.mp hu).2.1
  have huv : u < v := (Finset.mem_filter.mp hv).2.1
  have hOrder : ([p,q,r,s,t,u,v] : List ℕ).Pairwise (· < ·) := by simp; omega
  have htLower : lowerThreshold (nearPrefixProducts b c [p,q,r,s]) < t :=
    (Finset.mem_filter.mp ht).2.2.1
  have huLower : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) < u :=
    (Finset.mem_filter.mp hu).2.2.1
  have hProper4 := (near_fifth_threshold_bounds hb hc hp hq hr hs).2.1
  have hProper5 := extend_gap_of_above_threshold hProper4 htLower
  have hProper6 := extend_gap_of_above_threshold hProper5 huLower
  have hBound := hT6.trans (by decide : 17 * 10 ^ 28 ≤ 5 * 10 ^ 30)
  apply threshold_le_of_critical_tail
    (R := nearPrefixProducts b c []) (xs := [p,q,r,s,t,u,v]) hProper6 hBound hOrder
  exact hWindow

end OMA.Erdos1052Z11NearExactTwelveEighthThresholdSupport
