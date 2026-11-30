import Erdos1052Z11NearExactTwelveEighthTraversalAssembly
import Erdos1052Z11NearExactTwelveEighthChecksFirstNear
import Erdos1052Z11NearExactTwelveEighthSuffixFirstNear
import Erdos1052Z11NearExactTwelveEighthChecksFirstFarther
import Erdos1052Z11NearExactTwelveEighthSuffixFirstFarther
import Erdos1052Z11NearExactTwelveEighthChecksSecondNear
import Erdos1052Z11NearExactTwelveEighthSuffixSecondNear
import Erdos1052Z11NearExactTwelveEighthChecksSecondFarther
import Erdos1052Z11NearExactTwelveEighthSuffixSecondFarther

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

private theorem profile_checks {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (∀ x ∈ nearMinimumCandidateList b c, eighthSecondRowsCheck b c x = true) ∧
    (∀ row ∈ seedPairRows b c, eighthThirdRowsCheck b c row = true) ∧
    (∀ row ∈ seedHeadRows b c, eighthHeadCheck b c row = true) := by
  simp only [partners,closePrimes,Finset.mem_insert,Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact ⟨eighth_second_check_firstNear,eighth_third_check_firstNear,eighth_suffix_check_firstNear⟩
  · exact ⟨eighth_second_check_firstFarther,eighth_third_check_firstFarther,eighth_suffix_check_firstFarther⟩
  · exact ⟨eighth_second_check_secondNear,eighth_third_check_secondNear,eighth_suffix_check_secondNear⟩
  · exact ⟨eighth_second_check_secondFarther,eighth_third_check_secondFarther,eighth_suffix_check_secondFarther⟩

/-- Every critical six-prime prefix enters the window table with its exact endpoints. -/
theorem eighth_critical_window_of_catalogues {b c p q r s t u : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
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
  obtain ⟨hSecond,hThird,hSuffix⟩ := profile_checks hb hc
  exact eighth_critical_window_of_checks hb hc hSecond hThird hSuffix
    hp hq hr hs ht hu hCount hCritical hWindow

#print axioms eighth_critical_window_of_catalogues

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
