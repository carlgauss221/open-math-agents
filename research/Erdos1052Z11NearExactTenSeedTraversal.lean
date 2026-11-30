import Erdos1052Z11NearExactTenSeedWindowAssembly
import Erdos1052Z11NearExactTenSeedChecksFirstNear
import Erdos1052Z11NearExactTenSeedSuffixFirstNear
import Erdos1052Z11NearExactTenSeedChecksFirstFarther
import Erdos1052Z11NearExactTenSeedSuffixFirstFarther
import Erdos1052Z11NearExactTenSeedChecksSecondNear
import Erdos1052Z11NearExactTenSeedSuffixSecondNear
import Erdos1052Z11NearExactTenSeedChecksSecondFarther
import Erdos1052Z11NearExactTenSeedSuffixSecondFarther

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

private theorem checked_profiles {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (∀ x ∈ nearMinimumCandidateList b c, secondRowsCheck b c x = true) ∧
    (∀ row ∈ seedPairRows b c, thirdRowsCheck b c row = true) ∧
    (∀ row ∈ seedHeadRows b c, fullHeadCheck b c row = true) := by
  simp only [partners,closePrimes,Finset.mem_insert,Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact ⟨seed_second_check_firstNear,seed_third_check_firstNear,seed_suffix_check_firstNear⟩
  · exact ⟨seed_second_check_firstFarther,seed_third_check_firstFarther,seed_suffix_check_firstFarther⟩
  · exact ⟨seed_second_check_secondNear,seed_third_check_secondNear,seed_suffix_check_secondNear⟩
  · exact ⟨seed_second_check_secondFarther,seed_third_check_secondFarther,seed_suffix_check_secondFarther⟩

/-- The two-seed windows are empty for all six-prime prefixes admitted by the catalogs. -/
theorem near_exact_ten_seed_windows_checked {b c p q r s t u : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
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
  obtain ⟨hSecond,hThird,hSuffix⟩ := checked_profiles hb hc
  exact near_exact_ten_seed_windows_of_checks hb hc hSecond hThird hSuffix
    hp hq hr hs ht hu hOriginalCuts hSeedCuts

#print axioms near_exact_ten_seed_windows_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
