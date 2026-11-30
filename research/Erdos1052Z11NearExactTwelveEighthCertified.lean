import Erdos1052Z11NearExactTwelveEighthTraversal
import Erdos1052Z11NearExactTwelveEighthWindowsVerified
import Erdos1052Z11NearExactTwelveEighthThresholdSupport
import Erdos1052Z11NearExactTwelveEighthCut

namespace OMA.Erdos1052Z11NearExactTwelveEighthCertified

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open scoped BigOperators
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases (nearExactTwelveSeventhCandidates)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearFourthThresholds (criticalLower)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTwelveEighthTraversal (eighth_critical_window_of_catalogues)
open OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks (eighth_windows_verified)
open OMA.Erdos1052Z11NearExactTwelveEighthThresholdSupport (threshold_after_seven_of_critical_window)
open OMA.Erdos1052Z11NearExactTwelveEighthCut (near_exact_twelve_eighth_cut_of_threshold)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- Seven admissible choices leave a threshold of at most 5e30. -/
theorem near_exact_twelve_eighth_threshold {b c p q r s t u v : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hu : u ∈ nearExactTwelveSixthCandidates b c p q r s t)
    (hv : v ∈ nearExactTwelveSeventhCandidates b c p q r s t u)
    (hpCut : p < remainingCountCutoff 11 (nearPrefixProducts b c []))
    (hqCut : q < remainingCountCutoff 10 (nearPrefixProducts b c [p]))
    (hrCut : r < remainingCountCutoff 9 (nearPrefixProducts b c [p,q]))
    (hsCut : s < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r]))
    (htCut : t < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s]))
    (hT6 : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28) :
    lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) ≤ 5 * 10 ^ 30 := by
  apply threshold_after_seven_of_critical_window hb hc hp hq hr hs ht hu hv hT6
  intro K hpCrit hqCrit hrCrit hsCrit htCrit huCrit
  let R := nearPrefixProducts b c [p,q,r,s,t,u]
  let lo := max u (lowerThreshold R)
  let hi := criticalLower R (5 * 10 ^ 30)
  have hvLo : lo < v := max_lt_iff.mpr
    ⟨(Finset.mem_filter.mp hv).2.1, (Finset.mem_filter.mp hv).2.2.1⟩
  change hi < v
  by_cases hWindow : lo < hi
  · obtain ⟨block,hBlock,hP,hQ,hR,row,hRow,hS,hT,hU,hLo,hHi⟩ :=
      eighth_critical_window_of_catalogues hb hc hp hq hr hs ht hu
        ⟨hpCut,hqCut,hrCut,hsCut,htCut⟩
        ⟨hpCrit,hqCrit,hrCrit,hsCrit,htCrit,huCrit⟩ hWindow
    have hvRow : v ∈ nearExactTwelveSeventhCandidates b c block.p block.q block.r row.s row.t row.u := by
      simpa only [hP,hQ,hR,hS,hT,hU] using hv
    have hloRow : row.lo < v := by
      rw [hLo]
      exact hvLo
    have hExcluded := eighth_windows_verified hb hc block hBlock row hRow v hvRow hloRow
    rw [hHi] at hExcluded
    exact hExcluded
  · exact (Nat.le_of_not_gt hWindow).trans_lt hvLo

/-- The eighth exterior beyond the enlarged core is below 2.01e31
when exactly twelve exteriors lie outside the original core. Three remain. -/
theorem near_exact_twelve_eighth_cut {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hExact : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card = 12) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p D)))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p D))))),
      ∃ w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p D)))))),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧ u ∈ nearExactTwelveSixthCandidates b c p q r s t ∧
      v ∈ nearExactTwelveSeventhCandidates b c p q r s t u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧
      p < remainingCountCutoff 11 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 10 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 9 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s]) ∧
      u < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r,s,t]) ∧ u < 481 * 10 ^ 26 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) < v ∧
      v < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s,t,u]) ∧ v < 851 * 10 ^ 27 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) ≤ 5 * 10 ^ 30 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) < w ∧
      w < remainingCountCutoff 4 (nearPrefixProducts b c [p,q,r,s,t,u,v]) ∧ w < 201 * 10 ^ 29 ∧
      ((∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 103 ∧ j ≤ 29 ∧ F ⊆ availableFactors b c ∧
        F.card ≤ 3 ∧ w + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
        (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 38 ∧ j ≤ 10 ∧ d ∈ ([p,q,r,s,t,u,v] : List ℕ).toFinset ∧
          w + 1 = 2 ^ a * 11 ^ j * d) ∨
        (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 9 ∧ j ≤ 2 ∧ d ∈ ([p,q,r,s,t,u,v] : List ℕ).toFinset ∧
          f ∈ availableFactors b c ∧ f ≤ 165030587263 ∧ w + 1 = 2 ^ a * 11 ^ j * d * f)) ∧
      (P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p D)))))))).card = 3 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p D), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p D)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p D))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p D)))), u ≤ x) ∧
      (∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p D))))), v ≤ x) ∧
      ∀ x ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p D)))))), w ≤ x :=
  near_exact_twelve_eighth_cut_of_threshold h hS hm4 he4 hb hCore hc hcD
    (fun _ _ _ _ _ _ _ hp hq hr hs ht hu hv hpCut hqCut hrCut hsCut htCut hT6 =>
      near_exact_twelve_eighth_threshold hb hc hp hq hr hs ht hu hv hpCut hqCut hrCut hsCut htCut hT6)
    hExact

end OMA.Erdos1052Z11NearExactTwelveEighthCertified
