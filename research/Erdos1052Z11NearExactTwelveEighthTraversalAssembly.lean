import Erdos1052Z11NearExactTwelveEighthSuffixCoverage

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedPairRow SeedHeadRow seedPairRows seedHeadRows)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates nearMinimumCandidateList)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSeventhThresholds (scaledCritical)
open OMA.Erdos1052Z11NearFourthThresholds (criticalLower)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

/-- The finite head and suffix checks cover the critical windows with exact endpoints. -/
theorem eighth_critical_window_of_checks {b c p q r s t u : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hSecond : ∀ x ∈ nearMinimumCandidateList b c, eighthSecondRowsCheck b c x = true)
    (hThird : ∀ row ∈ seedPairRows b c, eighthThirdRowsCheck b c row = true)
    (hSuffix : ∀ row ∈ seedHeadRows b c, eighthHeadCheck b c row = true)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hu : u ∈ nearExactTwelveSixthCandidates b c p q r s t)
    (hCount :
      p < remainingCountCutoff 11 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 10 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 9 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s]))
    (hCritical :
      p ≤ scaledCritical (nearPrefixProducts b c []) eighthMaximum 7 ∧
      q ≤ scaledCritical (nearPrefixProducts b c [p]) eighthMaximum 6 ∧
      r ≤ scaledCritical (nearPrefixProducts b c [p,q]) eighthMaximum 5 ∧
      s ≤ scaledCritical (nearPrefixProducts b c [p,q,r]) eighthMaximum 4 ∧
      t ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s]) eighthMaximum 3 ∧
      u ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s,t]) eighthMaximum 2)
    (hWindow : max u (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u])) <
      criticalLower (nearPrefixProducts b c [p,q,r,s,t,u]) eighthMaximum) :
    ∃ block ∈ eighthWindowBlocks b c, block.p = p ∧ block.q = q ∧ block.r = r ∧
      ∃ row ∈ block.tails, row.s = s ∧ row.t = t ∧ row.u = u ∧
        row.lo = max u (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u])) ∧
        row.hi = criticalLower (nearPrefixProducts b c [p,q,r,s,t,u]) eighthMaximum := by
  obtain ⟨hpc,hqc,hrc,hsc,htc⟩ := hCount
  obtain ⟨hpk,hqk,hrk,hsk,htk,huk⟩ := hCritical
  obtain ⟨head,hHead,hFields⟩ := eighth_head_of_checks
    (hSecond p (List.mem_toFinset.mp hp)) hThird hq hr ⟨hpc,hpk⟩ ⟨hqc,hqk⟩ ⟨hrc,hrk⟩
  exact eighth_window_of_head_check hb hc hFields (hSuffix head hHead)
    hp hq hr hs ht hu ⟨hsc,hsk⟩ ⟨htc,htk⟩ huk hWindow

#print axioms eighth_critical_window_of_checks

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
