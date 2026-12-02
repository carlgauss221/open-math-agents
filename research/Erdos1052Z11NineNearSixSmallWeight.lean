import Erdos1052Z11NearExcludeTenLargeAtTwenty
import Erdos1052Z11NearFourteenSixthCut
import Erdos1052Z11NearSevenSmallExteriorProduct
import Erdos1052Z11NearSixPrefixWeight
import Erdos1052Z11NearUpToFifthPrimeCatalog
import Erdos1052Z11NearSixthCorePrimeCatalog
import Erdos1052Z11NearSixthSourcePrimeCatalog
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineNearSixSmallWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExcludeTenLargeAtTwenty (core45_near_twenty_effective_tail_cap)
open OMA.Erdos1052Z11NearFourteenSixthCut (near_fourteen_sixth_cut_of_tail_cap)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (close_fifth_limit_eq)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_bounds)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearFifthThresholds (near_fifth_threshold_bounds)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11NearFiveCandidateSupport
  (nearFirstFourCandidateList near_first_four_candidate_mem near_fifth_candidate_core_or_source)
open OMA.Erdos1052Z11NearSixthNestedParentData (near_nested_parent_mem)
open OMA.Erdos1052Z11NearGroupedSixthCoreMultipliers (near_grouped_sixth_core_multiplier_mem)
open OMA.Erdos1052Z11NearUpToFifthPrimeCatalog
  (near_five_first_four_mem near_five_fifth_core_mem near_five_fifth_source_mem)
open OMA.Erdos1052Z11NearSixCatalogData (nearFivePrimeList nearSixPrimeList)
open OMA.Erdos1052Z11NearSixthCorePrimeCatalog (near_sixth_core_candidate_mem)
open OMA.Erdos1052Z11NearSixthSourcePrimeCatalog (near_sixth_source_candidate_mem)
open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446 (nearHeadWeight)
open OMA.Erdos1052Z11NearSixPrefixWeight (near_prefix_through_six_weight_le_285)
open private close_mem_exterior near_five_mem_base_tail from Erdos1052Z11NearSevenSmallExteriorProduct
open private mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

/-- The close prime and its first six successors form a seven-element small
exterior set of binary successor weight at most 285. -/
theorem core45_near_nine_six_small_successor_weight_le_285 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 →
      ∃ V ⊆ S, V.card = 7 ∧ (∑ p ∈ V, padicValNat 2 (p + 1)) ≤ 285 := by
  intro P T S G hCount hNine
  let D := insert c (coreWith2179742219647188991 b)
  obtain ⟨hDP, hTail⟩ :=
    core45_near_twenty_effective_tail_cap h hS hb hCore hc hcD hCount hNine.ge
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu,
    hpList, hqList, hrList, hsList, htList, hpq, hqr, hrs, hst, htu,
    _, _, _, _, htCut, _, _, huCut, huHi, huShape, _, hpMin, _⟩ :=
    near_fourteen_sixth_cut_of_tail_cap h hS hm4 he4 hb hCore hc hcD hCount hDP hTail
  have hFiveTail := near_five_mem_base_tail hp hq hr hs ht
  have huTail : u ∈ P \ D := mem_base_tail (by
    intro a ha
    exact Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
      Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem ha) hu
  have hPrime (a : ℕ) (ha : a ∈ P \ D) : a.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp ha).1))
  have hFloor (a : ℕ) (ha : a ∈ P \ D) : 58922351164924629223 ≤ a :=
    (near_first_candidate_floor hb hc hpList).trans (hpMin a ha)
  have htTail : t ∈ P \ D := hFiveTail t (by simp)
  have hFourCatalog (a : ℕ) (ha : a ∈ ([p,q,r,s] : List ℕ)) :
      a ∈ nearFirstFourCandidateList b c := by
    obtain ⟨hpFour, hqFour, hrFour, hsFour⟩ :=
      near_first_four_candidate_mem hpList hqList hrList hsList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hpFour
    · exact hqFour
    · exact hrFour
    · exact hsFour
  have htMem : t ∈ nearFivePrimeList := by
    rcases near_fifth_candidate_core_or_source htList with hCoreLo | hCoreHi |
        ⟨a, ha, alpha, j, hAlpha, hJ, hShape⟩
    · apply near_five_first_four_mem hb hc
      simp only [nearFirstFourCandidateList, List.mem_append, hCoreLo, or_true, true_or]
    · exact near_five_fifth_core_mem hb hc hCoreHi
    · have hThreshold := (near_fifth_threshold_bounds hb hc hpList hqList hrList hsList).2.2.2
      have htHi : t < 22 * 10 ^ 26 :=
        (htCut.trans_le (remaining_count_cutoff_mono (k := 7) hThreshold)).trans
          (by decide : 7 * (27 * 10 ^ 24 + 2) + 1 < 22 * 10 ^ 26)
      exact near_five_fifth_source_mem (hPrime t htTail) (hFloor t htTail) htHi
        (near_nested_parent_mem hb hc (hFourCatalog a ha)) hAlpha hJ hShape
  have huMem : u ∈ nearSixPrimeList := by
    have huBound : u < 10 ^ 29 := huHi.trans (by decide)
    rcases huShape with ⟨alpha, j, F, hAlpha, _, hJ, hF, hCard, hShape⟩ |
      ⟨alpha, j, a, hAlpha, _, hJ, ha, hShape⟩
    · have hTwo : 2 ≤ (2 : ℕ) ^ alpha * 11 ^ j := by
        have hPow : 2 ≤ (2 : ℕ) ^ alpha := by
          simpa only [pow_one] using Nat.pow_le_pow_right Nat.zero_lt_two hAlpha
        exact hPow.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
      have hFit : 2 * (∏ a ∈ F, a) ≤ 10 ^ 29 := calc
        _ ≤ 2 ^ alpha * 11 ^ j * (∏ a ∈ F, a) := Nat.mul_le_mul_right _ hTwo
        _ = u + 1 := hShape.symm
        _ ≤ _ := Nat.succ_le_of_lt huBound
      exact near_sixth_core_candidate_mem hb hc (hPrime u huTail) (hFloor u huTail)
        huBound hAlpha hJ (near_grouped_sixth_core_multiplier_mem hb hc hF hCard hFit) hShape
    · have haMem : a ∈ nearFivePrimeList := by
        rcases List.mem_append.mp (show a ∈ [p,q,r,s] ++ [t] from List.mem_toFinset.mp ha)
            with hFour | hFifth
        · exact near_five_first_four_mem hb hc (hFourCatalog a hFour)
        · obtain rfl := List.mem_singleton.mp hFifth
          exact htMem
      exact near_sixth_source_candidate_mem (hPrime u huTail) (hFloor u huTail)
        huBound haMem hAlpha hJ hShape
  have htFiltered := htList
  unfold nearFifthCandidates at htFiltered
  have htFilter := (Finset.mem_filter.mp htFiltered).2
  have htLo : lowerThreshold (nearPrefixProducts b c [p,q,r,s]) < t := htFilter.2.1
  have htRel : t < 80 * lowerThreshold (nearPrefixProducts b c [p,q,r,s]) + 1 :=
    (close_fifth_limit_eq b c p q r s) ▸ htFilter.2.2.1
  have huRel : u < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r,s,t]) := by
    refine huCut.trans_le ?_
    unfold remainingCountCutoff
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 6 ≤ 8)) _
  have hWeight := near_prefix_through_six_weight_le_285 hb hc hpList hqList hrList hsList
    htMem huMem hst htu htLo htRel huRel
  let xs : List ℕ := [p,q,r,s,t,u]
  have hOutside (a : ℕ) (ha : a ∈ xs) : a ∈ P \ D := by
    rcases List.mem_append.mp (show a ∈ [p,q,r,s,t] ++ [u] from ha) with hFive | hSixth
    · exact hFiveTail a hFive
    · obtain rfl := List.mem_singleton.mp hSixth
      exact huTail
  have hOrder : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  have hcFresh : c ∉ xs := fun ha =>
    (Finset.mem_sdiff.mp (hOutside c ha)).2 (Finset.mem_insert_self _ _)
  have hDistinct : (c :: xs).Nodup := List.nodup_cons.mpr ⟨hcFresh, hOrder.imp ne_of_lt⟩
  refine ⟨(c :: xs).toFinset, ?_, List.toFinset_card_of_nodup hDistinct, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with rfl | ha
    · exact Finset.mem_filter.mpr
        ⟨close_mem_exterior h hb hc hcD, (close_prime_bounds hc).2.1.trans (by decide +kernel)⟩
    · obtain ⟨haP, haD⟩ := Finset.mem_sdiff.mp (hOutside a ha)
      have haT : a ∈ T := Finset.mem_sdiff.mpr
        ⟨haP, fun hCoreMem => haD (Finset.mem_insert_of_mem hCoreMem)⟩
      have haLe : a ≤ u := by
        simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact Finset.mem_filter.mpr
        ⟨haT, haLe.trans (huHi.le.trans (by decide : 481 * 10 ^ 26 ≤ (10 : ℕ) ^ 45))⟩
  · rw [List.sum_toFinset _ hDistinct]
    simp only [xs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    unfold nearHeadWeight at hWeight
    omega

#print axioms core45_near_nine_six_small_successor_weight_le_285

end OMA.Erdos1052Z11NineNearSixSmallWeight
