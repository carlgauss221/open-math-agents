import Erdos1052Z11NearOrderedSmallMinimaAtTwentyCuts
import Erdos1052Z11PrefixAbundanceGateOfBounds
import Erdos1052Z11NearOrderedSmallMinimaAtTwenty
import Erdos1052Z11Core45EighteenExteriorPrimes
import Erdos1052Z11NearSixLargeEighthSeedSupport
import Erdos1052Z11NearGroupedEighthCut
import Erdos1052Z11NearEighthCorePrimeCatalog
import Erdos1052Z11NearEighthSourcePrimeCatalog
import Erdos1052Z11NearEighthMixedPrimeCatalog
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNineSmallCatalogOfSevenLarge

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates near_fifth_exterior_cases)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (close_fifth_limit_eq)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_bounds)
open OMA.Erdos1052Z11NearSixLargeSevenSmallWeight (NearSixthCataloguedSuccessor)
open OMA.Erdos1052Z11NearSixLargeEighthSeedSupport
  (near_seven_catalogued_prime_mem_six near_eighth_candidate_mem_of_catalogued_minimum)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes
  (near_first_candidate_floor near_grouped_sixth_successor_shape)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearExactTwelveFifthThresholds (near_exact_twelve_fifth_threshold)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases
  (nearExactTwelveSeventhCandidates seventh_catalog_of_successor_shape)
open OMA.Erdos1052Z11NearExactTwelveSeventhSuccessorShapes (near_exact_twelve_seventh_successor_shape)
open OMA.Erdos1052Z11NearSixteenEighthThreshold (near_sixteen_eighth_threshold)
open OMA.Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes (near_sixteen_eighth_successor_shape)
open OMA.Erdos1052Z11NearSixCatalogData (nearFivePrimeList nearSixPrimeList near_five_prime_list_subset_six)
open OMA.Erdos1052Z11NearSevenCatalogData (nearSevenPrimeList near_six_prime_list_subset_seven)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeList near_seven_prime_list_subset_eight)
open OMA.Erdos1052Z11NearEighthCorePrimeCatalog (near_eighth_core_candidate_mem)
open OMA.Erdos1052Z11NearEighthSourcePrimeCatalog (near_eighth_source_candidate_mem)
open OMA.Erdos1052Z11NearEighthMixedPrimeCatalog (near_eighth_mixed_candidate_mem)
open OMA.Erdos1052Z11Core45EighteenExteriorPrimes (core45_requires_eighteen_exteriors)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361 (farPrefixGate361)
open OMA.Erdos1052Z11NearOrderedSmallMinimaAtTwenty (lt_of_gate_and_threshold threshold_lt_of_gate)
open OMA.Erdos1052Z11PrefixAbundanceGateOfBounds (core45_prefix_gate361_of_bounds)
open private append_catalog union_prefix_append from Erdos1052Z11NearOrderedSmallMinimaAtTwenty
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthTable)
open private close_mem_exterior near_five_mem_base_tail from Erdos1052Z11NearSevenSmallExteriorProduct
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private near_grouped_sixth_threshold_data from Erdos1052Z11NearGroupedSeventhCut
open private append_exterior_membership from Erdos1052Z11NearGroupedEighthCut
open private remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts
open private lt_next mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private first_five_covered from Erdos1052Z11ExcludeNearExactTen
open private before_sixth_mem_five from Erdos1052Z11NearSixLargeEighthSeedSupport

set_option maxRecDepth 22000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

/-- The close prime and the eight following minima lie in the existing
catalog when seven exteriors exceed the large-prime cutoff. -/
theorem core45_near_nine_small_catalog_at_twenty_of_seven_large {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 7 →
      ∃ U ⊆ S, U.card = 9 ∧ c ∈ U ∧
        (∀ x ∈ U, x ∈ closePrimes ∨ x ∈ nearEightPrimeList) ∧
        ∀ x ∈ U, ∀ y ∈ T \ U, x < y := by
  intro P T S G hCount hG
  let C := coreWith2179742219647188991 b
  let D := insert c C
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  have hcT : c ∈ T := close_mem_exterior h hb hc hcD
  have hcP : c ∈ P := (Finset.mem_sdiff.mp hcT).1
  have hDP : D ⊆ P := Finset.insert_subset hcP hCP
  have hcHi := (close_prime_bounds hc).2.1
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨hcT, hcHi.trans (by decide +kernel)⟩
  have hTCount : 18 ≤ T.card := core45_requires_eighteen_exteriors h hS hm4 he4 hb hCore
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun x => x ≤ (10 : ℕ) ^ 45)
  have hSCard : S.card ≤ 13 := by omega
  have hTailRel (ys : List ℕ) : T \ (c :: ys).toFinset = P \ (D ∪ ys.toFinset) := by
    ext p
    simp only [T, C, D, List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_union, not_or, and_assoc, and_left_comm]
  have hMinSmall (ys : List ℕ) (hSub : (c :: ys).toFinset ⊆ S) (hLen : (c :: ys).length ≤ 9) :
      ∃ x ∈ S \ (c :: ys).toFinset, x ∈ P \ (D ∪ ys.toFinset) ∧
        ∀ p ∈ P \ (D ∪ ys.toFinset), x ≤ p := by
    let Q := S \ (c :: ys).toFinset
    have hSize := Finset.card_sdiff_add_card_eq_card hSub
    have hYS := (List.toFinset_card_le (c :: ys)).trans hLen
    have hQ : Q.Nonempty := Finset.card_pos.mp (by change 0 < (S \ (c :: ys).toFinset).card; omega)
    let x := Q.min' hQ
    have hx : x ∈ Q := Q.min'_mem hQ
    have hxT : x ∈ T \ (c :: ys).toFinset :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1, (Finset.mem_sdiff.mp hx).2⟩
    refine ⟨x, hx, hTailRel ys ▸ hxT, ?_⟩
    intro p hp
    have hpT := Finset.mem_sdiff.mp ((hTailRel ys).symm ▸ hp)
    by_cases hpSmall : p ≤ (10 : ℕ) ^ 45
    · exact Q.min'_le p (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hpT.1, hpSmall⟩, hpT.2⟩)
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.trans (Nat.le_of_lt (Nat.lt_of_not_ge hpSmall))
  have hAppendS {ys : List ℕ} {x : ℕ} (hSub : (c :: ys).toFinset ⊆ S)
      (hx : x ∈ S \ (c :: ys).toFinset) : (c :: (ys ++ [x])).toFinset ⊆ S := by
    intro p hp
    rcases List.mem_append.mp (show p ∈ (c :: ys) ++ [x] from List.mem_toFinset.mp hp) with hOld | hNew
    · exact hSub (List.mem_toFinset.mpr hOld)
    · obtain rfl := List.mem_singleton.mp hNew
      exact (Finset.mem_sdiff.mp hx).1
  have hGate {ys : List ℕ} {x : ℕ} (hDistinct : (c :: ys).Nodup)
      (hSub : (c :: ys).toFinset ⊆ S) (hx : x ∈ S \ (c :: ys).toFinset)
      (hxMin : ∀ p ∈ P \ (D ∪ ys.toFinset), x ≤ p) :
      farPrefixGate361 (nearPrefixProducts b c ys) (12 - ys.length) x := by
    have hGate := core45_prefix_gate361_of_bounds (smallCap := 13)
      h hS hm4 he4 hb hCore hSCard hG.le hDistinct hSub hx
      (fun p hp => hxMin p (hTailRel ys ▸ (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1, (Finset.mem_sdiff.mp hp).2⟩)))
    have hRest : 13 - (c :: ys).length = 12 - ys.length := by
      simp only [List.length_cons]
      omega
    rw [hRest] at hGate
    exact hGate

  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, _, htHi, hpMin, _, _, _, htMin⟩ :=
    near_fifth_exterior_cases h hS hm4 he4 hb hCore hc hcD
  let xs₅ : List ℕ := [p, q, r, s, t]
  have hOuter₅ : ∀ x ∈ xs₅, x ∈ P \ D := near_five_mem_base_tail hp hq hr hs ht
  have hFloor (x : ℕ) (hx : x ∈ P \ D) : 58922351164924629223 ≤ x :=
    (near_first_candidate_floor hb hc hpList).trans (hpMin x hx)
  have hEarlyFloor {ys : List ℕ} (hOut : ∀ x ∈ ys, x ∈ P \ D) :
      ∀ x ∈ ys.toFinset, 41000000000000000000 ≤ x :=
    fun x hx => (by decide : 41000000000000000000 ≤ 58922351164924629223).trans
      (hFloor x (hOut x (List.mem_toFinset.mp hx)))
  have hcp : c < p :=
    (hcHi.trans_lt (by decide : 40937834332561810274 < 58922351164924629223)).trans_le (hFloor p hp)
  have hSmall₅ : (c :: xs₅).toFinset ⊆ S := by
    intro x hx
    rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | hxOld
    · exact hcS
    have hxT : x ∈ T := mem_base_tail (Finset.subset_insert c C) (hOuter₅ x hxOld)
    have hxLe : x ≤ t := by
      simp only [xs₅, List.mem_cons, List.not_mem_nil, or_false] at hxOld
      rcases hxOld with rfl | rfl | rfl | rfl | rfl <;> omega
    exact Finset.mem_filter.mpr ⟨hxT, hxLe.trans (htHi.le.trans (by decide +kernel))⟩
  have hDist₅ : (c :: xs₅).Nodup := (show (c :: xs₅).Pairwise (· < ·) by simp [xs₅]; omega).imp ne_of_lt
  have hThreshold₅ : lowerThreshold (nearPrefixProducts b c xs₅) ≤ 8 * 10 ^ 27 :=
    near_exact_twelve_fifth_threshold hb hc hpList hqList hrList hsList htList

  obtain ⟨u, huS, hu, huMin⟩ := hMinSmall xs₅ hSmall₅ (by change 6 ≤ 9; decide)
  have hUGate : farPrefixGate361 (nearPrefixProducts b c xs₅) 7 u := hGate hDist₅ hSmall₅ huS huMin
  have huShort : u < (2 : ℕ) ^ 96 := lt_of_gate_and_threshold hUGate hThreshold₅ (by decide +kernel)
  have hA₅Insert : D ∪ xs₅.toFinset = insert t (insert s (insert r (insert q (insert p D)))) := by
    ext x
    simp [xs₅, or_left_comm]
  have htu := lt_next htMin (hA₅Insert ▸ hu)
  obtain ⟨huAbove, hThreshold₆, huOld⟩ := near_grouped_sixth_threshold_data
    h hS hm4 he4 hb hCore hc hcD hp hq hr hs ht hu hpList hqList hrList hsList htList
    hpq hqr hrs hst htu hpMin huMin
  let xs₆ := xs₅ ++ [u]
  have hOuter₆ : ∀ x ∈ xs₆, x ∈ P \ D := append_exterior_membership hOuter₅ hu
  have hU₅ : xs₅.toFinset ⊆ P \ D := fun x hx => hOuter₅ x (List.mem_toFinset.mp hx)
  have hU₆ : xs₆.toFinset ⊆ P \ D := fun x hx => hOuter₆ x (List.mem_toFinset.mp hx)
  have hSmall₆ : (c :: xs₆).toFinset ⊆ S := hAppendS hSmall₅ huS
  have hDist₆ : (c :: xs₆).Nodup := (show (c :: xs₆).Pairwise (· < ·) by simp [xs₆, xs₅]; omega).imp ne_of_lt
  obtain ⟨v, hvS, hv, hvMin⟩ := hMinSmall xs₆ hSmall₆ (by change 7 ≤ 9; decide)
  have hVGate : farPrefixGate361 (nearPrefixProducts b c xs₆) 6 v := hGate hDist₆ hSmall₆ hvS hvMin
  have hvHi : v < 1191 * 10 ^ 27 := lt_of_gate_and_threshold hVGate hThreshold₆ (by decide +kernel)
  have huv := lt_next huMin (union_prefix_append D xs₅ u ▸ hv)
  have hvAbove := threshold_lt_of_gate hVGate
  have hvFloor := hFloor v (mem_base_tail Finset.subset_union_left hv)
  have hvOld (hvCut : v < remainingCountCutoff 5 (nearPrefixProducts b c xs₆)) :
      v ∈ nearExactTwelveSeventhCandidates b c p q r s t u := by
    have hvOldHi : v < 851 * 10 ^ 27 :=
      (hvCut.trans_le (remaining_count_cutoff_mono (k := 5) hThreshold₆)).trans (by decide)
    have hvShape := near_exact_twelve_seventh_successor_shape hP E hm4 he4 hb hc hDP
      hU₆ (hEarlyFloor hOuter₆) hv hvMin hvOldHi
    exact seventh_catalog_of_successor_shape hP E (by simp) hb hc hDP
      (hU₆.trans Finset.sdiff_subset) hv
      ((by decide : 41000000000000000000 < 58922351164924629223).trans_le hvFloor)
      huv hvAbove hvCut hvOldHi hvShape
  have hThreshold₇ := near_sixteen_eighth_threshold hb hc hpList hqList hrList hsList htList
    htu huv huAbove hvAbove hThreshold₆ huOld hvOld
  let xs₇ := xs₆ ++ [v]
  have hOuter₇ : ∀ x ∈ xs₇, x ∈ P \ D := append_exterior_membership hOuter₆ hv
  have hU₇ : xs₇.toFinset ⊆ P \ D := fun x hx => hOuter₇ x (List.mem_toFinset.mp hx)
  have hSmall₇ : (c :: xs₇).toFinset ⊆ S := hAppendS hSmall₆ hvS
  have hDist₇ : (c :: xs₇).Nodup :=
    (show (c :: xs₇).Pairwise (· < ·) by simp [xs₇, xs₆, xs₅]; omega).imp ne_of_lt
  obtain ⟨w, hwS, hw, hwMin⟩ := hMinSmall xs₇ hSmall₇ (by change 8 ≤ 9; decide)
  have hWGate : farPrefixGate361 (nearPrefixProducts b c xs₇) 5 w := hGate hDist₇ hSmall₇ hwS hwMin
  have hwHi : w < 301 * 10 ^ 29 := lt_of_gate_and_threshold hWGate hThreshold₇ (by decide +kernel)
  have hvw := lt_next hvMin (union_prefix_append D xs₆ v ▸ hw)
  let xs₈ := xs₇ ++ [w]
  have hCover₅ {x : ℕ} (hx : x ∈ xs₅.toFinset) : x ∈ beforeSixthTable b c :=
    first_five_covered hb hc hpList hqList hrList hsList htList (by simpa [xs₅] using hx)
  have hCat₅ (x : ℕ) (hx : x ∈ xs₅.toFinset) : x ∈ nearFivePrimeList :=
    before_sixth_mem_five hb hc (hCover₅ hx)
  have huShape : NearSixthCataloguedSuccessor b c u := by
    rcases near_grouped_sixth_successor_shape hP E hm4 he4 hb hc hDP hU₅
      (fun x hx => hFloor x (hU₅ hx)) hu huMin (huShort.trans (by decide +kernel)) with hCoreShape | ⟨a, j, d, ha, hj, hd, hEq⟩
    · exact Or.inl hCoreShape
    · exact Or.inr ⟨a, j, d, ha, hj, hCover₅ hd, hEq⟩
  have huCat : u ∈ nearSixPrimeList := by
    have huBase := mem_base_tail Finset.subset_union_left hu
    exact (near_seven_catalogued_prime_mem_six hb hc (hP u (Finset.mem_sdiff.mp hu).1).1
      huShort (Or.inr ⟨hFloor u huBase, huShape⟩)).resolve_left
        (fun hEq => (Finset.mem_sdiff.mp huBase).2 (hEq.symm ▸ Finset.mem_insert_self c C))
  have hCat₆ : ∀ x ∈ xs₆.toFinset, x ∈ nearSixPrimeList :=
    append_catalog hCat₅ near_five_prime_list_subset_six huCat
  have hvCat := near_eighth_candidate_mem_of_catalogued_minimum
    hP E hm4 he4 hb hc hDP hU₆ hCat₆ hv hvMin hvFloor hvHi
  have hCat₇ : ∀ x ∈ xs₇.toFinset, x ∈ nearSevenPrimeList :=
    append_catalog hCat₆ near_six_prime_list_subset_seven hvCat
  have hwCat : w ∈ nearEightPrimeList := by
    have hwPrime := (hP w (Finset.mem_sdiff.mp hw).1).1
    have hwFloor := hFloor w (mem_base_tail Finset.subset_union_left hw)
    rcases near_sixteen_eighth_successor_shape hP E hm4 he4 hb hc hDP hU₇
      (hEarlyFloor hOuter₇) hw hwMin hwHi with
      ⟨a, j, F, ha, _, hj, hF, hCard, hEq⟩ | ⟨a, j, d, ha, _, hj, hd, hEq⟩ |
        ⟨a, j, d, f, ha, _, hj, hd, hf, hfHi, hEq⟩
    · exact near_eighth_core_candidate_mem hb hc hwPrime hwFloor hwHi ha hj hF hCard hEq
    · exact near_eighth_source_candidate_mem hwPrime hwFloor hwHi (hCat₇ d hd) ha hj hEq
    · exact near_eighth_mixed_candidate_mem hb hc hwPrime hwFloor hwHi (hCat₇ d hd) hf hfHi ha hj hEq
  have hCat₈ : ∀ x ∈ xs₈.toFinset, x ∈ nearEightPrimeList :=
    append_catalog hCat₇ near_seven_prime_list_subset_eight hwCat
  let U := (c :: xs₈).toFinset
  have hUS : U ⊆ S := hAppendS hSmall₇ hwS
  have hOrder : (c :: xs₈).Pairwise (· < ·) := by
    simp [xs₈, xs₇, xs₆, xs₅]
    omega
  have hUCard : U.card = 9 := (List.toFinset_card_of_nodup (hOrder.imp ne_of_lt)).trans rfl
  refine ⟨U, hUS, hUCard, List.mem_toFinset.mpr List.mem_cons_self, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | hxRest
    · exact Or.inl hc
    · exact Or.inr (hCat₈ x (List.mem_toFinset.mpr hxRest))
  · have hEarlier : (c :: xs₇).toFinset ⊆ U := by
      intro x hx
      have hxList := List.mem_append_left [w] (List.mem_toFinset.mp hx)
      exact List.mem_toFinset.mpr hxList
    have hLast (x : ℕ) (hx : x ∈ U) : x ≤ w := by
      have hxList : x ∈ (c :: xs₇) ++ [w] := List.mem_toFinset.mp hx
      rcases List.mem_append.mp hxList with hxOld | hxW
      · have hSplit : ((c :: xs₇) ++ [w]).Pairwise (· < ·) := hOrder
        exact ((List.pairwise_append.mp hSplit).2.2 x hxOld w (by simp)).le
      · exact (List.mem_singleton.mp hxW).le
    intro x hx y hy
    obtain ⟨hyT, hyU⟩ := Finset.mem_sdiff.mp hy
    have hyOld : y ∈ T \ (c :: xs₇).toFinset :=
      Finset.mem_sdiff.mpr ⟨hyT, fun hMem => hyU (hEarlier hMem)⟩
    exact lt_of_le_of_ne ((hLast x hx).trans (hwMin y (hTailRel xs₇ ▸ hyOld)))
      (fun hEq => hyU (hEq ▸ hx))

#print axioms core45_near_nine_small_catalog_at_twenty_of_seven_large

end OMA.Erdos1052Z11NearNineSmallCatalogOfSevenLarge
