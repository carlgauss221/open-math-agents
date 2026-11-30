import Erdos1052Z11NearExactTenSeventhPairChecks
import Erdos1052Z11NearExactTenSeventhTraversalChecks
import Erdos1052Z11NearExactTenSeventhWindowChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeventhThresholds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCandidates)
open OMA.Erdos1052Z11NearFourthThresholds
  (near_fourth_threshold_bounds criticalLower threshold_bounds_of_critical)
open OMA.Erdos1052Z11NearFifthThresholds
  (near_fifth_threshold_bounds scaled_lt_of_threshold_le)
open OMA.Erdos1052Z11NearExactTenSixthThresholds (near_exact_ten_sixth_threshold)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSeventhWindowExclusion (seventh_window_empty_excludes)
open OMA.Erdos1052Z11NearExactTenSeventhWindowChecks (seventh_exception_window_checked)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private first_positive from Erdos1052Z11NearExactTenSixthThresholds

private theorem count_cut_le_next (k : ℕ) (R : ℕ × ℕ) :
    remainingCountCutoff k R ≤ remainingCountCutoff (k + 1) R :=
  Nat.add_le_add_right (Nat.mul_le_mul_right (lowerThreshold R + 2) (Nat.le_succ k)) 1

private theorem extend_gap_of_above_threshold {R : ℕ × ℕ} {x : ℕ}
    (hR : R.1 < 2 * R.2) (hX : lowerThreshold R < x) :
    (extendProducts R x).1 < 2 * (extendProducts R x).2 := by
  have hCross := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hR)).mp hX
  have hSum : x * (2 * R.2 - R.1) + R.1 * x = 2 * R.2 * x := by
    rw [Nat.mul_comm x, ← Nat.add_mul, Nat.sub_add_cancel hR.le]
  change R.1 * (x + 1) < 2 * (R.2 * x)
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
  omega

/-- For ten primes outside the original core and nine after inserting the close prime,
the six catalogue choices give a uniform upper bound for the seventh threshold. -/
theorem near_exact_ten_seventh_threshold {b c p q r s t u : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hu : u ∈ nearExactTenSixthCandidates b c p q r s t)
    (hpCut : p < remainingCountCutoff 9 (nearPrefixProducts b c []))
    (hqCut : q < remainingCountCutoff 8 (nearPrefixProducts b c [p]))
    (hrCut : r < remainingCountCutoff 7 (nearPrefixProducts b c [p,q]))
    (hsCut : s < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r]))
    (htCut : t < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s])) :
    lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28 := by
  let S := nearPrefixProducts b c [p,q]
  let T := nearPrefixProducts b c [p,q,r]
  let V := nearPrefixProducts b c [p,q,r,s]
  let W := nearPrefixProducts b c [p,q,r,s,t]
  have hPQ : p < q := by
    unfold nearSecondCandidates at hq
    exact (Finset.mem_filter.mp hq).2.1
  have hRLower : max q (lowerThreshold S) < r := by
    unfold nearThirdCandidates at hr
    have h := (Finset.mem_filter.mp hr).2
    exact max_lt_iff.mpr ⟨h.1,h.2.1⟩
  have hRS : r < s := by
    unfold nearFourthCandidates at hs
    exact (Finset.mem_filter.mp hs).2.1
  have ⟨hST,hVT⟩ : s < t ∧ lowerThreshold V < t := by
    unfold nearFifthCandidates at ht
    have h := (Finset.mem_filter.mp ht).2
    exact ⟨h.1,h.2.1⟩
  have ⟨hTU,hWU⟩ : t < u ∧ lowerThreshold W < u := by
    unfold nearExactTenSixthCandidates at hu
    have h := (Finset.mem_filter.mp hu).2
    exact ⟨h.1,h.2.1⟩
  obtain ⟨_,hTProper,_,hTUpper⟩ := near_fourth_threshold_bounds hb hc hp hq hr
  obtain ⟨hVDenom,hVProper,_,hVUpper⟩ := near_fifth_threshold_bounds hb hc hp hq hr hs
  have hWUpper := near_exact_ten_sixth_threshold hb hc hp hq hr hs ht
    (hpCut.trans_le (count_cut_le_next _ _)) (hqCut.trans_le (count_cut_le_next _ _))
    (hrCut.trans_le (count_cut_le_next _ _)) (hsCut.trans_le (count_cut_le_next _ _))
  have htPos := (Nat.zero_le s).trans_lt hST
  have hWDenom : 0 < W.2 := Nat.mul_pos hVDenom htPos
  have hWProper : W.1 < 2 * W.2 := extend_gap_of_above_threshold hVProper hVT
  have hTScale : (seventhMaximum + 2) * T.1 < 2 * (seventhMaximum + 1) * T.2 :=
    scaled_lt_of_threshold_le hTProper (hTUpper.trans (by decide +kernel))
  have hVScale : (seventhMaximum + 2) * V.1 < 2 * (seventhMaximum + 1) * V.2 :=
    scaled_lt_of_threshold_le hVProper (hVUpper.trans (by decide +kernel))
  have hWScale : (seventhMaximum + 2) * W.1 < 2 * (seventhMaximum + 1) * W.2 :=
    scaled_lt_of_threshold_le hWProper (hWUpper.trans (by decide +kernel))
  obtain ⟨hSScale,hRoute⟩ := seventh_pair_checks hb hc hp hq hpCut hqCut
  have afterFourth (h : scaledCritical V seventhMaximum 2 < t) :
      criticalLower W seventhMaximum < u := by
    have hcT := scaled_critical_le_after_insert (factor := 1) hVScale h
    change scaledCritical W seventhMaximum 1 ≤ t at hcT
    have hLe : criticalLower W seventhMaximum ≤ t := by
      simpa only [scaledCritical,criticalLower,one_mul] using hcT
    exact hLe.trans_lt hTU
  have afterThird (h : scaledCritical T seventhMaximum 3 < s) :
      criticalLower W seventhMaximum < u :=
    afterFourth ((scaled_critical_le_after_insert (factor := 2) hTScale h).trans_lt hST)
  have hCritical : criticalLower W seventhMaximum < u := by
    by_cases hThirdLarge : scaledCritical S seventhMaximum 4 < r
    · exact afterThird
        ((scaled_critical_le_after_insert (factor := 3) hSScale hThirdLarge).trans_lt hRS)
    by_cases hFourthLarge : scaledCritical T seventhMaximum 3 < s
    · exact afterThird hFourthLarge
    by_cases hFifthLarge : scaledCritical V seventhMaximum 2 < t
    · exact afterFourth hFifthLarge
    have hTable : (p,q) ∈ exceptionalPairList b c :=
      hRoute.resolve_left fun hDirect => hThirdLarge (hDirect.trans_lt hRLower)
    obtain ⟨row,hRow,hP,hQ,hR,hS,hT,hFloor,hCut⟩ := seventh_exception_of_checked_row
      (seventh_traversal_checked hb hc) hTable hr hs ht hrCut hsCut htCut
      (le_of_not_gt hThirdLarge) (le_of_not_gt hFourthLarge) (le_of_not_gt hFifthLarge)
    have hEmpty := seventh_exception_window_checked hb hc hRow
    simp only [hP,hQ,hR,hS,hT] at hEmpty
    have hLo : max t row.floor < u := max_lt_iff.mpr ⟨hTU,hFloor ▸ hWU⟩
    have hpPos := first_positive b hb c hc p hp
    have hqPos := hpPos.trans hPQ
    have hrPos := hqPos.trans ((le_max_left q (lowerThreshold S)).trans_lt hRLower)
    have hsPos := hrPos.trans hRS
    rw [hCut]
    exact seventh_window_empty_excludes hb hc hpPos hqPos hrPos hsPos htPos hEmpty hu hLo
  exact (threshold_bounds_of_critical hWDenom hWScale (Nat.zero_le _)
    ((Nat.zero_le t).trans_lt hTU) hCritical).2.2.2

end OMA.Erdos1052Z11NearExactTenSeventhThresholds
