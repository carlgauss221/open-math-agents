import Erdos1052Z11NearGroupedNinthCut
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearThresholdAfterEight488

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases (nearExactTwelveSeventhCandidates)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearExactTwelveEighthSuccessorShapes (near_exact_twelve_eighth_successor_shape)
open OMA.Erdos1052Z11NearExactTwelveCertifiedClosure (eighth_critical_windows)
open OMA.Erdos1052Z11NearSixteenNinthThreshold (near_sixteen_ninth_threshold)
open private remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts
open private threshold_after_eight_of_window from Erdos1052Z11NearExactTwelveNinthCut

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- The eight minima after a close prime bound the next abundance threshold
using only the preceding support and abundance constraints. -/
theorem near_eight_threshold_at_twenty {P : Finset ℕ} {m e b c p q r s t u v w : ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hDP : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU₇ : ([p,q,r,s,t,u,v] : List ℕ).toFinset ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hFloor₇ : ∀ x ∈ ([p,q,r,s,t,u,v] : List ℕ).toFinset, 41000000000000000000 ≤ x)
    (hw : w ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ ([p,q,r,s,t,u,v] : List ℕ).toFinset))
    (hwMin : ∀ x ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ ([p,q,r,s,t,u,v] : List ℕ).toFinset), w ≤ x)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s) (htu : t < u) (huv : u < v) (hvw : v < w)
    (huAbove : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) < u)
    (hvAbove : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) < v)
    (hwAbove : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) < w)
    (hT₆ : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28)
    (hT₇ : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) ≤ 5 * 10 ^ 30)
    (huOld : u < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r,s,t]) →
      u ∈ nearExactTwelveSixthCandidates b c p q r s t)
    (hvOld : v < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s,t,u]) →
      v ∈ nearExactTwelveSeventhCandidates b c p q r s t u)
    (hOrder₈ : ([p,q,r,s,t,u,v,w] : List ℕ).Pairwise (· < ·))
    (hwFloor : 41000000000000000000 < w) :
    lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v,w]) ≤ 10 ^ 37 := by
  have hwPrime := (hP w (Finset.mem_sdiff.mp hw).1).1
  refine near_sixteen_ninth_threshold hb hc hp hq hr hs ht htu huv hvw huAbove hvAbove hwAbove
    hT₆ hT₇ huOld hvOld ?_
  intro hpOld hqOld hrOld hsOld htOld _ _ hwOld huMem hvMem
  have hwOldHi : w < 201 * 10 ^ 29 :=
    (hwOld.trans_le (remaining_count_cutoff_mono (k := 4) hT₇)).trans
      (by decide : 4 * (5 * 10 ^ 30 + 2) + 1 < 201 * 10 ^ 29)
  have hwOldShape := near_exact_twelve_eighth_successor_shape hP E hm4 he4 hb hc hDP
    hU₇ hFloor₇ hw hwMin hwOldHi
  exact threshold_after_eight_of_window hb hc hp hq hr hs ht huMem hvMem hT₇ hOrder₈
    (fun hpK hqK hrK hsK htK huK hvK =>
      eighth_critical_windows hb hc hp hq hr hs ht huMem hvMem
        ⟨hpOld, hqOld, hrOld, hsOld, htOld⟩ hT₆ hT₇ (max_lt_iff.mpr ⟨hvw, hwAbove⟩)
        hwFloor hwOldHi hwOld hwPrime hwOldShape ⟨hpK, hqK, hrK, hsK, htK, huK, hvK⟩)

#print axioms near_eight_threshold_at_twenty

end OMA.Erdos1052Z11NearThresholdAfterEight488
