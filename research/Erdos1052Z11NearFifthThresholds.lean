import Erdos1052Z11NearFifthThresholdPairChecks
import Erdos1052Z11NearFifthThresholdExceptionalChecks

namespace OMA.Erdos1052Z11NearFifthThresholds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFourBounds (nearProducts)
open OMA.Erdos1052Z11NearFourthThresholds
  (near_fourth_threshold_bounds threshold_bounds_of_critical criticalLower)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

/-- The four selected primes leave a positive deficit and a bounded fifth threshold. -/
theorem near_fifth_threshold_bounds {b c p q r s : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r) :
    let R := extendProducts (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) s
    0 < R.2 ∧ R.1 < 2 * R.2 ∧ 4 * 10 ^ 19 ≤ lowerThreshold R ∧ lowerThreshold R ≤ 27 * 10 ^ 24 := by
  let S := afterTwo b c p q
  let T := extendProducts S r
  obtain ⟨hDenom,hGap,hLow,hHi⟩ := near_fourth_threshold_bounds hb hc hp hq hr
  have hScale : (fifthMaximum + 2) * T.1 < 2 * (fifthMaximum + 1) * T.2 :=
    scaled_lt_of_threshold_le hGap (hHi.trans (by decide +kernel))
  have hOrder : r < s := by
    unfold nearFourthCandidates at hs
    exact (Finset.mem_filter.mp hs).2.1
  have hRLower : max q (lowerThreshold S) < r := by
    unfold nearThirdCandidates at hr
    have h := (Finset.mem_filter.mp hr).2
    exact max_lt_iff.mpr ⟨h.1,h.2.1⟩
  obtain ⟨hScaleTwo,hRoute⟩ := fifth_pair_checks hb hc hp hq
  have hCritical : criticalLower T fifthMaximum < s := by
    by_cases hLarge : doubleCritical S fifthMaximum < r
    · exact (critical_lower_le_of_double hScaleTwo hLarge).trans_lt hOrder
    · have hException : (p,q) ∈ exceptionalPairs b c :=
        hRoute.resolve_left fun hDirect => hLarge (hDirect.trans_lt hRLower)
      exact fifth_exception_checks hb hc hException hr hs (le_of_not_gt hLarge)
  exact threshold_bounds_of_critical hDenom hScale hLow ((Nat.zero_le r).trans_lt hOrder) hCritical

end OMA.Erdos1052Z11NearFifthThresholds
