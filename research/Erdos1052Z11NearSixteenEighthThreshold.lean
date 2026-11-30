import Erdos1052Z11NearExactTwelveEighthCertified
import Erdos1052Z11NearExactTwelveSeventhThresholds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenEighthThreshold

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases (nearExactTwelveSeventhCandidates)
open OMA.Erdos1052Z11NearFifthThresholds (near_fifth_threshold_bounds)
open OMA.Erdos1052Z11NearExactTwelveEighthCertified (near_exact_twelve_eighth_threshold)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSeedCuts (threshold_le_of_extend)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private extend_gap_of_above_threshold from Erdos1052Z11NearExactTenSeventhThresholds
open private threshold_le_of_large_first small_of_threshold_le
  from Erdos1052Z11NearExactTwelveSeventhThresholds

set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

/-- The seven-prime prefix has threshold at most five times ten to the
thirtieth, using the certified small choices and an ordered-product
bound when a previous cutoff is exceeded. -/
theorem near_sixteen_eighth_threshold {b c p q r s t u v : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s) (htu : t < u) (huv : u < v)
    (huAbove : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) < u)
    (_hvAbove : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) < v)
    (hT6 : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28)
    (hu : u < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r,s,t]) →
      u ∈ nearExactTwelveSixthCandidates b c p q r s t)
    (hv : v < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s,t,u]) →
      v ∈ nearExactTwelveSeventhCandidates b c p q r s t u) :
    lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) ≤ 5 * 10 ^ 30 := by
  let S₀ := nearPrefixProducts b c []
  let S₁ := nearPrefixProducts b c [p]
  let S₂ := nearPrefixProducts b c [p,q]
  let S₃ := nearPrefixProducts b c [p,q,r]
  let S₄ := nearPrefixProducts b c [p,q,r,s]
  let S₅ := nearPrefixProducts b c [p,q,r,s,t]
  let S₆ := nearPrefixProducts b c [p,q,r,s,t,u]
  obtain ⟨_, hProper₄, _, _⟩ := near_fifth_threshold_bounds hb hc hp hq hr hs
  have htAbove : lowerThreshold S₄ < t := (Finset.mem_filter.mp ht).2.2.1
  have hProper₅ : S₅.1 < 2 * S₅.2 := extend_gap_of_above_threshold hProper₄ htAbove
  have hProper₆ : S₆.1 < 2 * S₆.2 := extend_gap_of_above_threshold hProper₅ huAbove
  have h₅ := threshold_le_of_extend (R := S₅) (x := u) hProper₆
  have h₄ := threshold_le_of_extend (R := S₄) (x := t) hProper₅
  have h₃ := threshold_le_of_extend (R := S₃) (x := s) h₄.1
  have h₂ := threshold_le_of_extend (R := S₂) (x := r) h₃.1
  have h₁ := threshold_le_of_extend (R := S₁) (x := q) h₂.1
  have h₀ := threshold_le_of_extend (R := S₀) (x := p) h₁.1
  have hSmall₆ : 4 * (lowerThreshold S₆ + 1) + 2 ≤ 5 * 10 ^ 30 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hT6 1)) 2).trans
      (by decide +kernel)
  have hSmall₅ := small_of_threshold_le h₅.2 hSmall₆
  have hSmall₄ := small_of_threshold_le h₄.2 hSmall₅
  have hSmall₃ := small_of_threshold_le h₃.2 hSmall₄
  have hSmall₂ := small_of_threshold_le h₂.2 hSmall₃
  have hSmall₁ := small_of_threshold_le h₁.2 hSmall₂
  have hSmall₀ := small_of_threshold_le h₀.2 hSmall₁
  have hpq : p < q := (Finset.mem_filter.mp hq).2.1
  have hqr : q < r := (Finset.mem_filter.mp hr).2.1
  have hrs : r < s := (Finset.mem_filter.mp hs).2.1
  have hst : s < t := (Finset.mem_filter.mp ht).2.1
  have hOrder : ([p,q,r,s,t,u,v] : List ℕ).Pairwise (· < ·) := by simp; omega
  have hOrderQ := (List.pairwise_cons.mp hOrder).2
  have hOrderR := (List.pairwise_cons.mp hOrderQ).2
  have hOrderS := (List.pairwise_cons.mp hOrderR).2
  have hOrderT := (List.pairwise_cons.mp hOrderS).2
  have hOrderU := (List.pairwise_cons.mp hOrderT).2
  have hOrderV := (List.pairwise_cons.mp hOrderU).2
  by_cases hpCut : p < remainingCountCutoff 11 S₀
  · by_cases hqCut : q < remainingCountCutoff 10 S₁
    · by_cases hrCut : r < remainingCountCutoff 9 S₂
      · by_cases hsCut : s < remainingCountCutoff 8 S₃
        · by_cases htCut : t < remainingCountCutoff 7 S₄
          · by_cases huCut : u < remainingCountCutoff 6 S₅
            · by_cases hvCut : v < remainingCountCutoff 5 S₆
              · exact near_exact_twelve_eighth_threshold hb hc hp hq hr hs ht (hu huCut) (hv hvCut)
                  hpCut hqCut hrCut hsCut htCut hT6
              · exact threshold_le_of_large_first (tail := []) hProper₆ hSmall₆ (by decide)
                  (le_of_not_gt hvCut) hOrderV
            · exact threshold_le_of_large_first (tail := [v]) hProper₅ hSmall₅ (by change 8 ≤ 18; decide)
                (le_of_not_gt huCut) hOrderU
          · exact threshold_le_of_large_first (tail := [u,v]) h₄.1 hSmall₄ (by change 12 ≤ 21; decide)
              (le_of_not_gt htCut) hOrderT
        · exact threshold_le_of_large_first (tail := [t,u,v]) h₃.1 hSmall₃ (by change 16 ≤ 24; decide)
            (le_of_not_gt hsCut) hOrderS
      · exact threshold_le_of_large_first (tail := [s,t,u,v]) h₂.1 hSmall₂ (by change 20 ≤ 27; decide)
          (le_of_not_gt hrCut) hOrderR
    · exact threshold_le_of_large_first (tail := [r,s,t,u,v]) h₁.1 hSmall₁ (by change 24 ≤ 30; decide)
        (le_of_not_gt hqCut) hOrderQ
  · exact threshold_le_of_large_first (tail := [q,r,s,t,u,v]) h₀.1 hSmall₀ (by change 28 ≤ 33; decide)
      (le_of_not_gt hpCut) hOrder

#print axioms near_sixteen_eighth_threshold

end OMA.Erdos1052Z11NearSixteenEighthThreshold
