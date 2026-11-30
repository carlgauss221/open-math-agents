import Erdos1052Z11NearExactTenSixthThresholds
import Erdos1052Z11NearExactTenSeventhArithmetic
import Erdos1052Z11NearExactTenSeedCuts

namespace OMA.Erdos1052Z11NearExactTwelveFifthThresholds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearFourthThresholds
  (criticalGap criticalLower near_fourth_threshold_bounds threshold_bounds_of_critical)
open OMA.Erdos1052Z11NearFifthThresholds (scaled_lt_of_threshold_le)
open OMA.Erdos1052Z11NearExactTenSixthThresholds (sixthMaximum near_exact_ten_sixth_threshold)
open OMA.Erdos1052Z11NearExactTenSeventhThresholds
  (scaledCritical scaled_critical_le_after_insert)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSeedCuts (threshold_le_of_extend)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

private theorem scaled_critical_lt_count_cut {S : ℕ × ℕ} {k j count : ℕ}
    (hProper : S.1 < 2 * S.2) (hSmall : 2 * (lowerThreshold S + 1) ≤ k)
    (hCount : 2 * j ≤ count) : scaledCritical S k j < remainingCountCutoff count S := by
  let T := lowerThreshold S
  let D := 2 * S.2 - S.1
  let G := criticalGap S k
  let N := (k + 2) * S.1
  have hA : S.1 < (T + 1) * D :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hProper)).mp (Nat.lt_succ_self T)
  have hG : 0 < G := Nat.sub_pos_of_lt (scaled_lt_of_threshold_le hProper (by omega : T ≤ k))
  have hGEq : G = (k + 1) * D - S.1 := by
    have hNumerator : (k + 2) * S.1 = (k + 1) * S.1 + S.1 := by ring
    unfold G criticalGap D
    rw [hNumerator, ← Nat.sub_sub, Nat.mul_sub]
    congr 2
    ring
  have hDoubleA : 2 * S.1 ≤ k * D := calc
    _ ≤ 2 * ((T + 1) * D) := Nat.mul_le_mul_left 2 hA.le
    _ = (2 * (T + 1)) * D := by ring
    _ ≤ _ := Nat.mul_le_mul_right D hSmall
  have hDoubleG : (k + 2) * D ≤ 2 * G := by
    rw [hGEq, Nat.mul_sub 2 ((k + 1) * D) S.1]
    apply Nat.le_sub_of_add_le
    calc
      _ ≤ (k + 2) * D + k * D := Nat.add_le_add_left hDoubleA _
      _ = _ := by ring
  have hN : N ≤ 2 * (T + 1) * G := calc
    _ ≤ (k + 2) * ((T + 1) * D) := Nat.mul_le_mul_left _ hA.le
    _ = (T + 1) * ((k + 2) * D) := by ring
    _ ≤ (T + 1) * (2 * G) := Nat.mul_le_mul_left _ hDoubleG
    _ = _ := by ring
  have hProd : j * N ≤ count * (T + 2) * G := calc
    _ ≤ j * (2 * (T + 1) * G) := Nat.mul_le_mul_left j hN
    _ = (2 * j) * (T + 1) * G := by ring
    _ ≤ _ := Nat.mul_le_mul_right G (Nat.mul_le_mul hCount (by omega))
  exact (Nat.div_lt_iff_lt_mul hG).mpr
    (hProd.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hG))

private theorem insert_bounds {S : ℕ × ℕ} {k x j : ℕ}
    (hScale : (k + 2) * S.1 < 2 * (k + 1) * S.2)
    (hx : scaledCritical S k (j + 1) < x) :
    (extendProducts S x).1 < 2 * (extendProducts S x).2 ∧
      lowerThreshold (extendProducts S x) ≤ k := by
  have hB : 0 < S.2 := Nat.pos_of_ne_zero fun h => by simp [h] at hScale
  have hCrit : criticalLower S k ≤ scaledCritical S k (j + 1) := by
    unfold criticalLower scaledCritical
    apply Nat.div_le_div_right
    calc
      (k + 2) * S.1 = 1 * ((k + 2) * S.1) := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hxPos := (Nat.zero_le _).trans_lt hx
  obtain ⟨_,hProper,_,hHi⟩ := threshold_bounds_of_critical hB hScale (Nat.zero_le _) hxPos
    (hCrit.trans_lt hx)
  exact ⟨hProper,hHi⟩

/-- A sufficiently large first entry bounds the threshold after inserting the ordered suffix. -/
private theorem ordered_tail_threshold {S : ℕ × ℕ} {k x : ℕ} {tail : List ℕ}
    (hScale : (k + 2) * S.1 < 2 * (k + 1) * S.2)
    (hx : scaledCritical S k (tail.length + 1) < x)
    (hOrder : (x :: tail).Pairwise (· < ·)) :
    lowerThreshold ((x :: tail).foldl extendProducts S) ≤ k := by
  induction tail generalizing S x with
  | nil => exact (insert_bounds hScale hx).2
  | cons y rest ih =>
    have hAfter := insert_bounds hScale hx
    have hNextScale := scaled_lt_of_threshold_le hAfter.1 hAfter.2
    have hXY : x < y := (List.pairwise_cons.mp hOrder).1 y (by simp)
    have hNext := (scaled_critical_le_after_insert (factor := rest.length + 1) hScale hx).trans_lt hXY
    exact ih hNextScale hNext (List.pairwise_cons.mp hOrder).2

private theorem threshold_le_of_large_first {S : ℕ × ℕ} {k count x : ℕ} {tail : List ℕ}
    (hProper : S.1 < 2 * S.2) (hSmall : 2 * (lowerThreshold S + 1) ≤ k)
    (hCount : 2 * (tail.length + 1) ≤ count) (hx : remainingCountCutoff count S ≤ x)
    (hOrder : (x :: tail).Pairwise (· < ·)) :
    lowerThreshold ((x :: tail).foldl extendProducts S) ≤ k :=
  ordered_tail_threshold (scaled_lt_of_threshold_le hProper (by omega))
    ((scaled_critical_lt_count_cut hProper hSmall hCount).trans_le hx) hOrder

/-- The first five catalog choices bound the threshold, including the twelve-exterior case.
If one of the earlier cutoffs fails, every subsequent choice is large enough for the
ordered-suffix estimate. When all four hold, the checked windows of the earlier result apply. -/
theorem near_exact_twelve_fifth_threshold {b c p q r s t : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s) :
    lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) ≤ 8 * 10 ^ 27 := by
  let S₀ := nearPrefixProducts b c []
  let S₁ := nearPrefixProducts b c [p]
  let S₂ := nearPrefixProducts b c [p,q]
  let S₃ := nearPrefixProducts b c [p,q,r]
  obtain ⟨_,h₃,_,hUpper⟩ := near_fourth_threshold_bounds hb hc hp hq hr
  have h₂ := threshold_le_of_extend (R := S₂) (x := r) h₃
  have h₁ := threshold_le_of_extend (R := S₁) (x := q) h₂.1
  have h₀ := threshold_le_of_extend (R := S₀) (x := p) h₁.1
  have hSmall₃ : 2 * (lowerThreshold S₃ + 1) ≤ sixthMaximum :=
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hUpper 1)).trans (by decide +kernel)
  have hSmall₂ := (Nat.mul_le_mul_left 2 (Nat.add_le_add_right h₂.2 1)).trans hSmall₃
  have hSmall₁ := (Nat.mul_le_mul_left 2 (Nat.add_le_add_right h₁.2 1)).trans hSmall₂
  have hSmall₀ := (Nat.mul_le_mul_left 2 (Nat.add_le_add_right h₀.2 1)).trans hSmall₁
  have hpq : p < q := (Finset.mem_filter.mp hq).2.1
  have hqr : q < r := (Finset.mem_filter.mp hr).2.1
  have hrs : r < s := (Finset.mem_filter.mp hs).2.1
  have hst : s < t := (Finset.mem_filter.mp ht).2.1
  have hOrder : ([p,q,r,s,t] : List ℕ).Pairwise (· < ·) := by simp; omega
  have hOrderQ := (List.pairwise_cons.mp hOrder).2
  have hOrderR := (List.pairwise_cons.mp hOrderQ).2
  have hOrderS := (List.pairwise_cons.mp hOrderR).2
  by_cases hpCut : p < remainingCountCutoff 10 S₀
  · by_cases hqCut : q < remainingCountCutoff 9 S₁
    · by_cases hrCut : r < remainingCountCutoff 8 S₂
      · by_cases hsCut : s < remainingCountCutoff 7 S₃
        · exact near_exact_ten_sixth_threshold hb hc hp hq hr hs ht hpCut hqCut hrCut hsCut
        · exact threshold_le_of_large_first (tail := [t]) h₃ hSmall₃ (by change 4 ≤ 7; decide)
            (le_of_not_gt hsCut) hOrderS
      · exact threshold_le_of_large_first (tail := [s,t]) h₂.1 hSmall₂ (by change 6 ≤ 8; decide)
          (le_of_not_gt hrCut) hOrderR
    · exact threshold_le_of_large_first (tail := [r,s,t]) h₁.1 hSmall₁ (by change 8 ≤ 9; decide)
        (le_of_not_gt hqCut) hOrderQ
  · exact threshold_le_of_large_first (tail := [q,r,s,t]) h₀.1 hSmall₀ (by change 10 ≤ 10; decide)
      (le_of_not_gt hpCut) hOrder

#print axioms near_exact_twelve_fifth_threshold

end OMA.Erdos1052Z11NearExactTwelveFifthThresholds
