import Erdos1052Z11NearExactTenSeedHeadCoverage
import Erdos1052Z11NearExactTenSeedSlice
import Erdos1052Z11NearExactTenSeedSpanChecks
import Erdos1052Z11NearExactTenSeedCuts

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates nearMinimumCandidateList)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCandidates)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSeedCuts (seededRemainingCutoff)
open OMA.Erdos1052Z11NearExactTenSeedWindowRound (roundedSeedWindowUpper)
open OMA.Erdos1052Z11NearExactTenSeedCore (nearSeedCoreGapOK)
open OMA.Erdos1052Z11NearExactTenEarlySourceGaps (nearSeedEarlyGapOK)
open OMA.Erdos1052Z11NearExactTenSeventhSourceGap
  (seventhSeedSourceEmpty seventhSeedMixedEmpty)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

set_option maxRecDepth 29000
set_option maxHeartbeats 5000000

/-- Link the independently checked head and suffix computations to the exclusion windows. -/
theorem near_exact_ten_seed_windows_of_checks {b c p q r s t u : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hSecond : ∀ x ∈ nearMinimumCandidateList b c, secondRowsCheck b c x = true)
    (hThird : ∀ row ∈ seedPairRows b c, thirdRowsCheck b c row = true)
    (hSuffix : ∀ row ∈ seedHeadRows b c, fullHeadCheck b c row = true)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s) (hu : u ∈ nearExactTenSixthCandidates b c p q r s t)
    (hOriginalCuts :
      p < remainingCountCutoff 9 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 8 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 7 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s]))
    (hSeedCuts :
      p < seededRemainingCutoff 7 (nearPrefixProducts b c []) ∧
      q < seededRemainingCutoff 6 (nearPrefixProducts b c [p]) ∧
      r < seededRemainingCutoff 5 (nearPrefixProducts b c [p,q]) ∧
      s < seededRemainingCutoff 4 (nearPrefixProducts b c [p,q,r]) ∧
      t < seededRemainingCutoff 3 (nearPrefixProducts b c [p,q,r,s]) ∧
      u < seededRemainingCutoff 2 (nearPrefixProducts b c [p,q,r,s,t])) :
    let T := lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u])
    let H := roundedSeedWindowUpper T
    ∃ lo hi i j : ℕ, lo ≤ T ∧ H ≤ hi ∧ nearSeedCoreGapOK b c i lo hi = true ∧
      nearSeedEarlyGapOK b c j lo hi = true ∧ seventhSeedSourceEmpty u T H = true ∧
      seventhSeedMixedEmpty u T H = true := by
  obtain ⟨hpCut,hqCut,hrCut,hsCut,htCut⟩ := hOriginalCuts
  obtain ⟨hpSeed,hqSeed,hrSeed,hsSeed,htSeed,huSeed⟩ := hSeedCuts
  obtain ⟨row,hRow,hFields⟩ := seed_head_of_checks (hSecond p (List.mem_toFinset.mp hp)) hThird
    hq hr hpCut hqCut hrCut hpSeed hqSeed hrSeed
  obtain ⟨span,hLo,hHi,hSpan,hPure,hMixed⟩ := seed_windows_from_head hb hc hFields
    (hSuffix row hRow) (seed_span_checks hb hc) hs ht hu hsCut htCut hsSeed htSeed huSeed
  obtain ⟨hCore,hEarly⟩ := by simpa only [seedSpanCheck,Bool.and_eq_true] using hSpan
  exact ⟨span.lo,span.hi,span.coreIndex,span.earlyIndex,hLo,hHi,hCore,hEarly,hPure,hMixed⟩

#print axioms near_exact_ten_seed_windows_of_checks

end OMA.Erdos1052Z11NearExactTenSeedTraversal
