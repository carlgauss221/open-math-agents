import Erdos1052Z11NearExactTwelveFifthThresholds
import Erdos1052Z11NearExactTenSeventhThresholds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveSeventhThresholds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCandidates)
open OMA.Erdos1052Z11NearFourthThresholds (criticalGap)
open OMA.Erdos1052Z11NearFifthThresholds
  (near_fifth_threshold_bounds scaled_lt_of_threshold_le)
open OMA.Erdos1052Z11NearExactTwelveFifthThresholds (near_exact_twelve_fifth_threshold)
open OMA.Erdos1052Z11NearExactTenSeventhThresholds
  (near_exact_ten_seventh_threshold scaledCritical seventhMaximum)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSeedCuts (threshold_le_of_extend)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private ordered_tail_threshold from Erdos1052Z11NearExactTwelveFifthThresholds
open private extend_gap_of_above_threshold from Erdos1052Z11NearExactTenSeventhThresholds

private theorem scaled_critical_lt_count_cut {S : ℕ × ℕ} {k j count : ℕ}
    (hProper : S.1 < 2 * S.2) (hSmall : 4 * (lowerThreshold S + 1) + 2 ≤ k)
    (hCount : 4 * j ≤ 3 * count) : scaledCritical S k j < remainingCountCutoff count S := by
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
  have hFourG : 3 * (k + 2) * D ≤ 4 * G := by
    rw [hGEq, Nat.mul_sub 4 ((k + 1) * D) S.1]
    apply Nat.le_sub_of_add_le
    calc
      _ ≤ 3 * (k + 2) * D + 4 * ((T + 1) * D) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 4 hA.le) _
      _ = (3 * (k + 2) + 4 * (T + 1)) * D := by ring
      _ ≤ (4 * (k + 1)) * D := Nat.mul_le_mul_right D (by omega)
      _ = _ := by ring
  have hThreeN : 3 * N ≤ 4 * (T + 1) * G := calc
    _ = (3 * (k + 2)) * S.1 := by simp only [N, mul_assoc]
    _ ≤ (3 * (k + 2)) * ((T + 1) * D) := Nat.mul_le_mul_left _ hA.le
    _ = (T + 1) * (3 * (k + 2) * D) := by ring
    _ ≤ (T + 1) * (4 * G) := Nat.mul_le_mul_left _ hFourG
    _ = _ := by ring
  have hProd₃ : 3 * (j * N) ≤ 3 * (count * (T + 2) * G) := calc
    _ = j * (3 * N) := by ring
    _ ≤ j * (4 * (T + 1) * G) := Nat.mul_le_mul_left j hThreeN
    _ = (4 * j) * (T + 1) * G := by ring
    _ ≤ (3 * count) * (T + 2) * G :=
      Nat.mul_le_mul_right G (Nat.mul_le_mul hCount (by omega))
    _ = _ := by ring
  have hProd : j * N ≤ count * (T + 2) * G := by omega
  exact (Nat.div_lt_iff_lt_mul hG).mpr
    (hProd.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hG))

private theorem threshold_le_of_large_first {S : ℕ × ℕ} {k count x : ℕ} {tail : List ℕ}
    (hProper : S.1 < 2 * S.2) (hSmall : 4 * (lowerThreshold S + 1) + 2 ≤ k)
    (hCount : 4 * (tail.length + 1) ≤ 3 * count) (hx : remainingCountCutoff count S ≤ x)
    (hOrder : (x :: tail).Pairwise (· < ·)) :
    lowerThreshold ((x :: tail).foldl extendProducts S) ≤ k :=
  ordered_tail_threshold (scaled_lt_of_threshold_le hProper (by omega))
    ((scaled_critical_lt_count_cut hProper hSmall hCount).trans_le hx) hOrder

private theorem small_of_threshold_le {S T : ℕ × ℕ} {k : ℕ}
    (h : lowerThreshold S ≤ lowerThreshold T) (hBound : 4 * (lowerThreshold T + 1) + 2 ≤ k) :
    4 * (lowerThreshold S + 1) + 2 ≤ k := by omega

/-- The old sixth-prime catalogue controls a small sixth choice. A larger choice or
an earlier cutoff violation bounds the ordered suffix by comparison of products. -/
theorem near_exact_twelve_seventh_threshold {b c p q r s t u : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s) (htu : t < u)
    (hu : u < remainingCountCutoff 4 (nearPrefixProducts b c [p,q,r,s,t]) →
      u ∈ nearExactTenSixthCandidates b c p q r s t) :
    lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28 := by
  let S₀ := nearPrefixProducts b c []
  let S₁ := nearPrefixProducts b c [p]
  let S₂ := nearPrefixProducts b c [p,q]
  let S₃ := nearPrefixProducts b c [p,q,r]
  let S₄ := nearPrefixProducts b c [p,q,r,s]
  let S₅ := nearPrefixProducts b c [p,q,r,s,t]
  obtain ⟨_,hProper₄,_,_⟩ := near_fifth_threshold_bounds hb hc hp hq hr hs
  have hT : lowerThreshold S₄ < t := (Finset.mem_filter.mp ht).2.2.1
  have hProper₅ : S₅.1 < 2 * S₅.2 := extend_gap_of_above_threshold hProper₄ hT
  have h₄ := threshold_le_of_extend (R := S₄) (x := t) hProper₅
  have h₃ := threshold_le_of_extend (R := S₃) (x := s) h₄.1
  have h₂ := threshold_le_of_extend (R := S₂) (x := r) h₃.1
  have h₁ := threshold_le_of_extend (R := S₁) (x := q) h₂.1
  have h₀ := threshold_le_of_extend (R := S₀) (x := p) h₁.1
  have hUpper := near_exact_twelve_fifth_threshold hb hc hp hq hr hs ht
  have hSmall₅ : 4 * (lowerThreshold S₅ + 1) + 2 ≤ seventhMaximum :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hUpper 1)) 2).trans
      (by decide +kernel)
  have hSmall₄ := small_of_threshold_le h₄.2 hSmall₅
  have hSmall₃ := small_of_threshold_le h₃.2 hSmall₄
  have hSmall₂ := small_of_threshold_le h₂.2 hSmall₃
  have hSmall₁ := small_of_threshold_le h₁.2 hSmall₂
  have hSmall₀ := small_of_threshold_le h₀.2 hSmall₁
  have hpq : p < q := (Finset.mem_filter.mp hq).2.1
  have hqr : q < r := (Finset.mem_filter.mp hr).2.1
  have hrs : r < s := (Finset.mem_filter.mp hs).2.1
  have hst : s < t := (Finset.mem_filter.mp ht).2.1
  have hOrder : ([p,q,r,s,t,u] : List ℕ).Pairwise (· < ·) := by simp; omega
  have hOrderQ := (List.pairwise_cons.mp hOrder).2
  have hOrderR := (List.pairwise_cons.mp hOrderQ).2
  have hOrderS := (List.pairwise_cons.mp hOrderR).2
  have hOrderT := (List.pairwise_cons.mp hOrderS).2
  have hOrderU := (List.pairwise_cons.mp hOrderT).2
  by_cases hpCut : p < remainingCountCutoff 9 S₀
  · by_cases hqCut : q < remainingCountCutoff 8 S₁
    · by_cases hrCut : r < remainingCountCutoff 7 S₂
      · by_cases hsCut : s < remainingCountCutoff 6 S₃
        · by_cases htCut : t < remainingCountCutoff 5 S₄
          · by_cases huCut : u < remainingCountCutoff 4 S₅
            · exact near_exact_ten_seventh_threshold hb hc hp hq hr hs ht (hu huCut)
                hpCut hqCut hrCut hsCut htCut
            · exact threshold_le_of_large_first (tail := []) hProper₅ hSmall₅ (by decide)
                (le_of_not_gt huCut) hOrderU
          · exact threshold_le_of_large_first (tail := [u]) h₄.1 hSmall₄ (by change 8 ≤ 15; decide)
              (le_of_not_gt htCut) hOrderT
        · exact threshold_le_of_large_first (tail := [t,u]) h₃.1 hSmall₃ (by change 12 ≤ 18; decide)
            (le_of_not_gt hsCut) hOrderS
      · exact threshold_le_of_large_first (tail := [s,t,u]) h₂.1 hSmall₂ (by change 16 ≤ 21; decide)
          (le_of_not_gt hrCut) hOrderR
    · exact threshold_le_of_large_first (tail := [r,s,t,u]) h₁.1 hSmall₁ (by change 20 ≤ 24; decide)
        (le_of_not_gt hqCut) hOrderQ
  · exact threshold_le_of_large_first (tail := [q,r,s,t,u]) h₀.1 hSmall₀ (by change 24 ≤ 27; decide)
      (le_of_not_gt hpCut) hOrder

#print axioms near_exact_twelve_seventh_threshold

end OMA.Erdos1052Z11NearExactTwelveSeventhThresholds
