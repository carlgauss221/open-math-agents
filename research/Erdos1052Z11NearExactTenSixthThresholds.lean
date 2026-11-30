import Erdos1052Z11NearExactTenSixthPairChecks
import Erdos1052Z11NearExactTenSixthTraversalChecks
import Erdos1052Z11NearExactTenSixthWindowChecks

namespace OMA.Erdos1052Z11NearExactTenSixthThresholds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearFourthThresholds
  (near_fourth_threshold_bounds criticalLower threshold_bounds_of_critical)
open OMA.Erdos1052Z11NearFifthThresholds
  (near_fifth_threshold_bounds scaled_lt_of_threshold_le doubleCritical critical_lower_le_of_double)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSixthWindowExclusion (fifth_window_empty_excludes)
open OMA.Erdos1052Z11NearExactTenSixthWindowChecks (fifth_exception_window_checked)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

private theorem first_positive : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ p ∈ nearMinimumCandidates b c, 0 < p := by
  decide +kernel

/-- In the exactly-ten branch, the first five catalogue choices bound the sixth threshold. -/
theorem near_exact_ten_sixth_threshold {b c p q r s t : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hpCut : p < remainingCountCutoff 10 (nearPrefixProducts b c []))
    (hqCut : q < remainingCountCutoff 9 (nearPrefixProducts b c [p]))
    (hrCut : r < remainingCountCutoff 8 (nearPrefixProducts b c [p,q]))
    (hsCut : s < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r])) :
    lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) ≤ 8 * 10 ^ 27 := by
  let S := nearPrefixProducts b c [p,q]
  let T := nearPrefixProducts b c [p,q,r]
  let V := nearPrefixProducts b c [p,q,r,s]
  obtain ⟨_,hTProper,_,hTUpper⟩ := near_fourth_threshold_bounds hb hc hp hq hr
  obtain ⟨hVDenom,hVProper,hVLower,hVUpper⟩ := near_fifth_threshold_bounds hb hc hp hq hr hs
  have hTScale : (sixthMaximum + 2) * T.1 < 2 * (sixthMaximum + 1) * T.2 :=
    scaled_lt_of_threshold_le hTProper (hTUpper.trans (by decide +kernel))
  have hVScale : (sixthMaximum + 2) * V.1 < 2 * (sixthMaximum + 1) * V.2 :=
    scaled_lt_of_threshold_le hVProper (hVUpper.trans (by decide +kernel))
  have hRLower : max q (lowerThreshold S) < r := by
    unfold nearThirdCandidates at hr
    have h := (Finset.mem_filter.mp hr).2
    exact max_lt_iff.mpr ⟨h.1,h.2.1⟩
  have hRS : r < s := by
    unfold nearFourthCandidates at hs
    exact (Finset.mem_filter.mp hs).2.1
  have hPQ : p < q := by
    unfold nearSecondCandidates at hq
    exact (Finset.mem_filter.mp hq).2.1
  have ⟨hST,hVT⟩ : s < t ∧ lowerThreshold V < t := by
    unfold nearFifthCandidates at ht
    have h := (Finset.mem_filter.mp ht).2
    exact ⟨h.1,h.2.1⟩
  obtain ⟨hSScale,hRoute⟩ := sixth_pair_checks hb hc hp hq hpCut hqCut
  have hCritical : criticalLower V sixthMaximum < t := by
    by_cases hThirdLarge : tripleCritical S sixthMaximum < r
    · have hDouble : doubleCritical T sixthMaximum < s :=
        (double_critical_le_of_triple hSScale hThirdLarge).trans_lt hRS
      exact (critical_lower_le_of_double hTScale hDouble).trans_lt hST
    by_cases hFourthLarge : doubleCritical T sixthMaximum < s
    · exact (critical_lower_le_of_double hTScale hFourthLarge).trans_lt hST
    have hTable : (p,q) ∈ exceptionalPairList b c :=
      hRoute.resolve_left fun hDirect => hThirdLarge (hDirect.trans_lt hRLower)
    obtain ⟨row,hRow,hP,hQ,hR,hS,hFloor,hCut⟩ := sixth_exception_of_prefix hb hc hTable hr hs
      hrCut hsCut (le_of_not_gt hThirdLarge) (le_of_not_gt hFourthLarge)
    have hEmpty := fifth_exception_window_checked hb hc hRow
    simp only [hP,hQ,hR,hS] at hEmpty
    have hLo : max s row.floor < t := max_lt_iff.mpr ⟨hST,hFloor ▸ hVT⟩
    have hpPos := first_positive b hb c hc p hp
    have hqPos := hpPos.trans hPQ
    have hrPos := hqPos.trans ((le_max_left q (lowerThreshold S)).trans_lt hRLower)
    have hsPos := hrPos.trans hRS
    rw [hCut]
    exact fifth_window_empty_excludes hpPos hqPos hrPos hsPos hEmpty ht hLo
  exact (threshold_bounds_of_critical hVDenom hVScale hVLower
    ((Nat.zero_le s).trans_lt hST) hCritical).2.2.2

end OMA.Erdos1052Z11NearExactTenSixthThresholds
