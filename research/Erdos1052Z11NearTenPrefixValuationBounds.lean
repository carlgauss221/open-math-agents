import Erdos1052Z11NearPrefixWeightCatalog
import Erdos1052Z11NearSevenSmallExteriorProduct
import Erdos1052Z11NearGroupedSeventhCut
import Erdos1052Z11NearGroupedEighthCut
import Erdos1052Z11NearGroupedNinthCut
import Erdos1052Z11NearUpToFifthPrimeCatalog
import Erdos1052Z11NearSixthCorePrimeCatalog
import Erdos1052Z11NearSixthSourcePrimeCatalog
import Erdos1052Z11NearSeventhCorePrimeCatalog
import Erdos1052Z11NearSeventhSourcePrimeCatalog
import Erdos1052Z11NearSeventhMixedPrimeCatalog
import Erdos1052Z11NearEighthCorePrimeCatalog
import Erdos1052Z11NearEighthSourcePrimeCatalog
import Erdos1052Z11NearEighthMixedPrimeCatalog
import Erdos1052Z11NearNinthCorePrimeCatalog
import Erdos1052Z11NearNinthSourcePrimeCatalog
import Erdos1052Z11NearNinthMixedPrimeCatalog
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTenPrefixValuationBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_sixth_exterior_cutoff_with_first_min)
open OMA.Erdos1052Z11NearGroupedSeventhCut (near_grouped_seventh_cut_of_sixth)
open OMA.Erdos1052Z11NearGroupedEighthCut (near_grouped_eighth_cut_of_seventh)
open OMA.Erdos1052Z11NearGroupedNinthCut (near_grouped_ninth_cut_of_eighth)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes
  (near_first_candidate_floor near_grouped_sixth_successor_shape)
open OMA.Erdos1052Z11NearFiveCandidateSupport
  (nearFirstFourCandidateList near_first_four_candidate_mem near_fifth_candidate_core_or_source)
open OMA.Erdos1052Z11NearSixthNestedParentData (near_nested_parent_mem)
open OMA.Erdos1052Z11NearGroupedSixthCoreMultipliers (near_grouped_sixth_core_multiplier_mem)
open OMA.Erdos1052Z11NearSixCatalogData
  (nearFivePrimeList nearSixPrimeList near_five_prime_list_subset_six)
open OMA.Erdos1052Z11NearSevenCatalogData (nearSevenPrimeList near_six_prime_list_subset_seven)
open OMA.Erdos1052Z11NearEightCatalogData
  (nearEightPrimeList near_seven_prime_list_subset_eight)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_eight_prime_list_subset_nine)
open OMA.Erdos1052Z11NearUpToFifthPrimeCatalog
  (near_five_first_four_mem near_five_fifth_core_mem near_five_fifth_source_mem)
open OMA.Erdos1052Z11NearSixthCorePrimeCatalog (near_sixth_core_candidate_mem)
open OMA.Erdos1052Z11NearSixthSourcePrimeCatalog (near_sixth_source_candidate_mem)
open OMA.Erdos1052Z11NearSeventhCorePrimeCatalog (near_seventh_core_candidate_mem)
open OMA.Erdos1052Z11NearSeventhSourcePrimeCatalog (near_seventh_source_candidate_mem)
open OMA.Erdos1052Z11NearSeventhMixedPrimeCatalog (near_seventh_mixed_candidate_mem)
open OMA.Erdos1052Z11NearEighthCorePrimeCatalog (near_eighth_core_candidate_mem)
open OMA.Erdos1052Z11NearEighthSourcePrimeCatalog (near_eighth_source_candidate_mem)
open OMA.Erdos1052Z11NearEighthMixedPrimeCatalog (near_eighth_mixed_candidate_mem)
open OMA.Erdos1052Z11NearNinthCorePrimeCatalog (near_ninth_core_candidate_mem)
open OMA.Erdos1052Z11NearNinthSourcePrimeCatalog (near_ninth_source_candidate_mem)
open OMA.Erdos1052Z11NearNinthMixedPrimeCatalog (near_ninth_mixed_candidate_mem)
open OMA.Erdos1052Z11NearFourthExterior (closeFourthLimit)
open OMA.Erdos1052Z11NearFourthThresholds (near_fourth_threshold_bounds)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_bounds)
open OMA.Erdos1052Z11NearPrefixWeightCatalog (first_four_weights_le next_four_weights_le)
open private close_mem_exterior near_five_mem_base_tail from Erdos1052Z11NearSevenSmallExteriorProduct
open private append_exterior_membership from Erdos1052Z11NearGroupedEighthCut
open private mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

private theorem catalog_append {xs old new : List ℕ} {x : ℕ}
    (hOld : ∀ d ∈ xs.toFinset, d ∈ old) (hSub : ∀ d ∈ old, d ∈ new) (hx : x ∈ new) :
    ∀ d ∈ (xs ++ [x]).toFinset, d ∈ new := by
  intro d hd
  rcases List.mem_append.mp (List.mem_toFinset.mp hd) with hd | hd
  · exact hSub d (hOld d (List.mem_toFinset.mpr hd))
  · obtain rfl := List.mem_singleton.mp hd
    exact hx

private theorem ordered_nine {p q r s t u v w z : ℕ}
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (htu : t < u) (huv : u < v) (hvw : v < w) (hwz : w < z) :
    ([p, q, r, s, t, u, v, w, z] : List ℕ).Pairwise (· < ·) := by
  simp
  omega

private theorem joined_weights {a b c d e f g h i j : ℕ}
    (hClose : a ≤ 30) (hEarly : b + (c + (d + e)) ≤ 218)
    (hLate : f + (g + (h + i)) ≤ 337) (hLast : j ≤ 125) :
    a + (b + (c + (d + (e + (f + (g + (h + (i + j)))))))) ≤ 726 := by
  omega

/-- The close prime and the next nine exterior minima lie in the small
exterior set and contribute at most 726 to the binary successor valuation.
The non-close members belong to the common ninth-prime catalog. -/
theorem core45_near_ten_small_prefix_weight_le_726 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    ∃ U ⊆ S, U.card = 10 ∧ (∑ x ∈ U, padicValNat 2 (x + 1)) ≤ 726 ∧
      ∀ x ∈ U, x ∈ closePrimes ∨ x ∈ nearNinePrimeList := by
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let S := (P \ C).filter (fun p => p ≤ 10 ^ 45)
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, htu, htHi, huHi, hpMin, huMin⟩ :=
    core45_near_sixth_exterior_cutoff_with_first_min h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨v, hv, huv, hvHi, hvMin, hvShape⟩ :=
    near_grouped_seventh_cut_of_sixth h hS hm4 he4 hb hCore hc hcD hCount
      hp hq hr hs ht hu hpList hqList hrList hsList htList hpq hqr hrs hst htu huHi hpMin huMin
  obtain ⟨w, hw, hvw, hwHi, hwMin, hwShape⟩ :=
    near_grouped_eighth_cut_of_seventh h hS hm4 he4 hb hCore hc hcD hCount
      hp hq hr hs ht hu hv hpList hqList hrList hsList htList hpq hqr hrs hst htu huv
      huHi hvHi hpMin huMin hvMin
  obtain ⟨z, hz, hwz, hzHi, _, hzShape⟩ :=
    near_grouped_ninth_cut_of_eighth h hS hm4 he4 hb hCore hc hcD hCount
      hp hq hr hs ht hu hv hw hpList hqList hrList hsList htList hpq hqr hrs hst htu huv hvw
      huHi hvHi hwHi hpMin huMin hvMin hwMin
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  let xs₄ : List ℕ := [p, q, r, s]
  let xs₅ : List ℕ := [p, q, r, s, t]
  let xs₆ : List ℕ := [p, q, r, s, t, u]
  let xs₇ : List ℕ := [p, q, r, s, t, u, v]
  let xs₈ : List ℕ := [p, q, r, s, t, u, v, w]
  let xs₉ : List ℕ := [p, q, r, s, t, u, v, w, z]
  let late : List ℕ := [t, u, v, w]
  have hOuter₅ : ∀ x ∈ xs₅, x ∈ P \ D := near_five_mem_base_tail hp hq hr hs ht
  have hOuter₆ : ∀ x ∈ xs₆, x ∈ P \ D := append_exterior_membership hOuter₅ hu
  have hOuter₇ : ∀ x ∈ xs₇, x ∈ P \ D := append_exterior_membership hOuter₆ hv
  have hOuter₈ : ∀ x ∈ xs₈, x ∈ P \ D := append_exterior_membership hOuter₇ hw
  have hOuter₉ : ∀ x ∈ xs₉, x ∈ P \ D := append_exterior_membership hOuter₈ hz
  have hcT : c ∈ P \ C := close_mem_exterior h hb hc hcD
  have hDP : D ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hcT).1 hCP
  have hFloor : ∀ x ∈ P \ D, 58922351164924629223 ≤ x :=
    fun x hx => (near_first_candidate_floor hb hc hpList).trans (hpMin x hx)
  have hU₅ : xs₅.toFinset ⊆ P \ D := fun _ hx => hOuter₅ _ (List.mem_toFinset.mp hx)
  have hUFloor : ∀ x ∈ xs₅.toFinset, 58922351164924629223 ≤ x :=
    fun x hx => hFloor x (hU₅ hx)
  have hFourCatalog (d : ℕ) (hd : d ∈ xs₄) : d ∈ nearFirstFourCandidateList b c := by
    obtain ⟨hpFour, hqFour, hrFour, hsFour⟩ :=
      near_first_four_candidate_mem hpList hqList hrList hsList
    simp only [xs₄, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hpFour
    · exact hqFour
    · exact hrFour
    · exact hsFour
  have htCatalog : t ∈ nearFivePrimeList := by
    rcases near_fifth_candidate_core_or_source htList with hCoreLo | hCoreHi |
        ⟨d, hd, a, j, ha, hj, hShape⟩
    · apply near_five_first_four_mem hb hc
      simp only [nearFirstFourCandidateList, List.mem_append, hCoreLo, or_true, true_or]
    · exact near_five_fifth_core_mem hb hc hCoreHi
    · exact near_five_fifth_source_mem (hP t (Finset.mem_sdiff.mp ht).1).1
        (hFloor t (hOuter₅ t (by simp [xs₅]))) htHi
        (near_nested_parent_mem hb hc (hFourCatalog d hd)) ha hj hShape
  have hFiveCatalog : ∀ d ∈ xs₅.toFinset, d ∈ nearFivePrimeList :=
    catalog_append (xs := xs₄) (old := nearFivePrimeList) (new := nearFivePrimeList) (x := t)
      (fun d hd => near_five_first_four_mem hb hc (hFourCatalog d (List.mem_toFinset.mp hd)))
      (fun _ hd => hd) htCatalog
  have huCatalog : u ∈ nearSixPrimeList := by
    have huPrime := (hP u (Finset.mem_sdiff.mp hu).1).1
    have huLo := hFloor u (mem_base_tail Finset.subset_union_left hu)
    rcases near_grouped_sixth_successor_shape hP E hm4 he4 hb hc hDP hU₅ hUFloor
        hu huMin huHi with ⟨a, j, F, ha, hj, hF, hCard, hShape⟩ | ⟨a, j, d, ha, hj, hd, hShape⟩
    · have huSucc : u + 1 ≤ (10 : ℕ) ^ 29 := Nat.succ_le_of_lt huHi
      rw [hShape] at huSucc
      have hTwo : 2 ≤ (2 : ℕ) ^ a := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
      have hCoeff : 2 ≤ (2 : ℕ) ^ a * 11 ^ j := hTwo.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 11)))
      have hBound : 2 * (∏ d ∈ F, d) ≤ (10 : ℕ) ^ 29 :=
        (Nat.mul_le_mul_right _ hCoeff).trans huSucc
      exact near_sixth_core_candidate_mem hb hc huPrime huLo huHi ha hj
        (near_grouped_sixth_core_multiplier_mem hb hc hF hCard hBound) hShape
    · exact near_sixth_source_candidate_mem huPrime huLo huHi (hFiveCatalog d hd) ha hj hShape
  have hSixCatalog : ∀ d ∈ xs₆.toFinset, d ∈ nearSixPrimeList :=
    catalog_append (xs := xs₅) (old := nearFivePrimeList)
      (new := nearSixPrimeList) (x := u) hFiveCatalog near_five_prime_list_subset_six huCatalog
  have hvCatalog : v ∈ nearSevenPrimeList := by
    have hvPrime := (hP v (Finset.mem_sdiff.mp hv).1).1
    have hvLo := hFloor v (mem_base_tail Finset.subset_union_left hv)
    rcases hvShape with ⟨a, j, F, ha, _, hj, hF, hCard, hShape⟩ |
        ⟨a, j, d, ha, _, hj, hd, hShape⟩ |
        ⟨a, j, d, f, ha, _, hj, hd, hf, hfHi, hShape⟩
    · exact near_seventh_core_candidate_mem hb hc hvPrime hvLo hvHi ha hj hF hCard hShape
    · exact near_seventh_source_candidate_mem hvPrime hvLo hvHi (hSixCatalog d hd) ha hj hShape
    · exact near_seventh_mixed_candidate_mem hb hc hvPrime hvLo hvHi (hSixCatalog d hd) hf hfHi ha hj hShape
  have hSevenCatalog : ∀ d ∈ xs₇.toFinset, d ∈ nearSevenPrimeList :=
    catalog_append (xs := xs₆) (old := nearSixPrimeList)
      (new := nearSevenPrimeList) (x := v) hSixCatalog near_six_prime_list_subset_seven hvCatalog
  have hwCatalog : w ∈ nearEightPrimeList := by
    have hwPrime := (hP w (Finset.mem_sdiff.mp hw).1).1
    have hwLo := hFloor w (mem_base_tail Finset.subset_union_left hw)
    rcases hwShape with ⟨a, j, F, ha, _, hj, hF, hCard, hShape⟩ |
        ⟨a, j, d, ha, _, hj, hd, hShape⟩ |
        ⟨a, j, d, f, ha, _, hj, hd, hf, hfHi, hShape⟩
    · exact near_eighth_core_candidate_mem hb hc hwPrime hwLo hwHi ha hj hF hCard hShape
    · exact near_eighth_source_candidate_mem hwPrime hwLo hwHi (hSevenCatalog d hd) ha hj hShape
    · exact near_eighth_mixed_candidate_mem hb hc hwPrime hwLo hwHi (hSevenCatalog d hd) hf hfHi ha hj hShape
  have hEightCatalog : ∀ d ∈ xs₈.toFinset, d ∈ nearEightPrimeList :=
    catalog_append (xs := xs₇) (old := nearSevenPrimeList)
      (new := nearEightPrimeList) (x := w) hSevenCatalog near_seven_prime_list_subset_eight hwCatalog
  have hzCatalog : z ∈ nearNinePrimeList := by
    have hzPrime := (hP z (Finset.mem_sdiff.mp hz).1).1
    have hzLo := hFloor z (mem_base_tail Finset.subset_union_left hz)
    rcases hzShape with ⟨a, j, F, ha, _, hj, hF, hCard, hShape⟩ |
        ⟨a, j, d, ha, _, hj, hd, hShape⟩ |
        ⟨a, j, d, f, ha, _, hj, hd, hf, hfHi, hShape⟩
    · exact near_ninth_core_candidate_mem hb hc hzPrime hzLo hzHi ha hj hF hCard hShape
    · exact near_ninth_source_candidate_mem hzPrime hzLo hzHi (hEightCatalog d hd) ha hj hShape
    · exact near_ninth_mixed_candidate_mem hb hc hzPrime hzLo hzHi (hEightCatalog d hd) hf hfHi ha hj hShape
  have hNineCatalog : ∀ d ∈ xs₉.toFinset, d ∈ nearNinePrimeList :=
    catalog_append (xs := xs₈) (old := nearEightPrimeList)
      (new := nearNinePrimeList) (x := z) hEightCatalog near_eight_prime_list_subset_nine hzCatalog
  have hsHi : s < 94 * 10 ^ 24 := (Finset.mem_filter.mp hsList).2.2.2.1.trans_le (calc
    closeFourthLimit b c p q r ≤ 72 * (125 * 10 ^ 22) + 1 :=
      Nat.add_le_add_right
        (Nat.mul_le_mul_left 72 (near_fourth_threshold_bounds hb hc hpList hqList hrList).2.2.2) 1
    _ ≤ _ := by decide +kernel)
  have hOrder : (xs₄ ++ late ++ [z]).Pairwise (· < ·) :=
    ordered_nine hpq hqr hrs hst htu huv hvw hwz
  have hOrder₈ := (List.pairwise_append.mp hOrder).1
  have hEarlyDistinct : xs₄.Nodup := (List.pairwise_append.mp hOrder₈).1.imp ne_of_lt
  have hLateDistinct : late.Nodup := (List.pairwise_append.mp hOrder₈).2.1.imp ne_of_lt
  have hDistinct : xs₉.Nodup := hOrder.imp ne_of_lt
  have hFirstCap : (∑ d ∈ xs₄.toFinset, padicValNat 2 (d + 1)) ≤ 218 := by
    refine first_four_weights_le ((List.toFinset_card_of_nodup hEarlyDistinct).trans rfl) ?_
    intro d hd
    have hdList := List.mem_toFinset.mp hd
    refine List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨near_five_first_four_mem hb hc (hFourCatalog d hdList), decide_eq_true ?_⟩)
    simp only [xs₄, List.mem_cons, List.not_mem_nil, or_false] at hdList
    rcases hdList with rfl | rfl | rfl | rfl
    · exact (hpq.trans (hqr.trans hrs)).trans hsHi
    · exact (hqr.trans hrs).trans hsHi
    · exact hrs.trans hsHi
    · exact hsHi
  have hNextCap : (∑ d ∈ late.toFinset, padicValNat 2 (d + 1)) ≤ 337 := by
    refine next_four_weights_le ((List.toFinset_card_of_nodup hLateDistinct).trans rfl) ?_
    intro d hd
    have hdFull : d ∈ xs₈ := List.mem_append_right xs₄ (List.mem_toFinset.mp hd)
    exact List.mem_toFinset.mpr (hEightCatalog d (List.mem_toFinset.mpr hdFull))
  have hzWeight : padicValNat 2 (z + 1) ≤ 125 := binary_weight_le_of_bound hzHi (by decide +kernel)
  have hcWeight : padicValNat 2 (c + 1) ≤ 30 :=
    (by decide +kernel : ∀ x ∈ closePrimes, padicValNat 2 (x + 1) ≤ 30) c hc
  have hNoClose : c ∉ xs₉.toFinset := fun hcIn =>
    (Finset.mem_sdiff.mp (hOuter₉ c (List.mem_toFinset.mp hcIn))).2 (Finset.mem_insert_self c C)
  have hVS : xs₉.toFinset ⊆ S := by
    intro x hx
    have hxList : x ∈ (xs₄ ++ late) ++ [z] := List.mem_toFinset.mp hx
    have hxHi : x ≤ z := by
      rcases List.mem_append.mp hxList with hxPrev | hxLast
      · exact ((List.pairwise_append.mp hOrder).2.2 x hxPrev z (List.mem_singleton_self z)).le
      · obtain rfl := List.mem_singleton.mp hxLast
        exact le_rfl
    exact Finset.mem_filter.mpr
      ⟨mem_base_tail (Finset.subset_insert c C) (hOuter₉ x (List.mem_toFinset.mp hx)),
        hxHi.trans (hzHi.le.trans (by decide +kernel))⟩
  have hcS : c ∈ S := Finset.mem_filter.mpr
    ⟨hcT, (close_prime_bounds hc).2.1.trans (by decide +kernel)⟩
  refine ⟨insert c xs₉.toFinset, Finset.insert_subset hcS hVS, ?_, ?_, ?_⟩
  · exact (Finset.card_insert_of_notMem hNoClose).trans
      ((congrArg (· + 1) (List.toFinset_card_of_nodup hDistinct)).trans rfl)
  · rw [Finset.sum_insert hNoClose, List.sum_toFinset _ hDistinct]
    rw [List.sum_toFinset _ hEarlyDistinct] at hFirstCap
    rw [List.sum_toFinset _ hLateDistinct] at hNextCap
    simp only [xs₉, xs₄, late, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      at hFirstCap hNextCap ⊢
    exact joined_weights hcWeight hFirstCap hNextCap hzWeight
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl hc
    · exact Or.inr (hNineCatalog x hx)

#print axioms core45_near_ten_small_prefix_weight_le_726

end OMA.Erdos1052Z11NearTenPrefixValuationBounds
