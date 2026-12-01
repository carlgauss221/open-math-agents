import Erdos1052Z11NearHeavyPrefixHeadsAt2446Computed
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidateList nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearEightCandidates
  (nearEightCoreCandidates nearEightSourcePairs)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (rawList raw_list_mem)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open OMA.Erdos1052Z11NearSecondData (closeSecondLimit)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private secondRaw second_mem_raw from Erdos1052Z11NearExactTenSeedHeadCoverage
open private fourthSupport from Erdos1052Z11NearExactTwelveEighthSuffixCoverage

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

private theorem exact_second_mem {b c p q : ℕ} (hq : q ∈ nearSecondCandidates b c p) :
    q ∈ exactSecondChoicesAt2446 b c p :=
  List.mem_filter.mpr ⟨second_mem_raw hq, decide_eq_true (Finset.mem_filter.mp hq).2⟩

private theorem exact_third_mem {b c p q r : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hr : r ∈ nearThirdCandidates b c p q) :
    r ∈ exactThirdChoicesAt2446 b c p q := by
  obtain ⟨hRaw, hGuard⟩ := Finset.mem_filter.mp hr
  have hLow := max_lt_iff.mpr ⟨hGuard.1, hGuard.2.1⟩
  have hHi := Nat.le_of_lt_succ hGuard.2.2.1
  exact List.mem_filter.mpr ⟨near_rank_four_window_mem hb hc (raw_list_mem hRaw) hLow hHi,
    decide_eq_true hGuard.2.2.2⟩

private theorem exact_fourth_mem {b c p q r s : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hs : s ∈ nearFourthCandidates b c p q r) :
    s ∈ exactFourthChoicesAt2446 b c p q r := by
  obtain ⟨hRaw, hGuard⟩ := Finset.mem_filter.mp hs
  have hLow := max_lt_iff.mpr ⟨hGuard.1, hGuard.2.1⟩
  have hHi := Nat.le_of_lt_succ hGuard.2.2.1
  exact List.mem_filter.mpr ⟨near_rank_four_window_mem hb hc (raw_list_mem hRaw) hLow hHi,
    decide_eq_true hGuard.2.2.2⟩

theorem computed_near_high_head_mem {b c p q r s : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (hWeight : 108 ≤ nearHeadWeight c p q r s) : (p,q,r,s) ∈ computedNearHighHeadRows b c p := by
  rw [computedNearHighHeadRows, if_pos (List.mem_toFinset.mp hp)]
  apply List.mem_flatMap.mpr
  refine ⟨q, (List.mem_insertionSort (· ≤ ·)).mpr (exact_second_mem hq), ?_⟩
  unfold computedHighRowsAtSecond
  exact List.mem_flatMap.mpr ⟨r, (List.mem_insertionSort (· ≤ ·)).mpr (exact_third_mem hb hc hr),
    List.mem_map.mpr ⟨s, (List.mem_insertionSort (· ≤ ·)).mpr (List.mem_filter.mpr
      ⟨exact_fourth_mem hb hc hs, decide_eq_true hWeight⟩), rfl⟩⟩

#print axioms computed_near_high_head_mem

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
