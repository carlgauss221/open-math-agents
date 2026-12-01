import Erdos1052Z11NearOrderedSmallMinimaAtTwentyCuts
import Erdos1052Z11NearPrefixAbundanceGate488
import Erdos1052Z11NearThresholdAfterEight488
import Erdos1052Z11Core45EighteenExteriorPrimes
import Erdos1052Z11NearSixLargeEighthSeedSupport
import Erdos1052Z11NearGroupedEighthCut
import Erdos1052Z11NearEighthCorePrimeCatalog
import Erdos1052Z11NearEighthSourcePrimeCatalog
import Erdos1052Z11NearEighthMixedPrimeCatalog
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearOrderedSmallMinimaAtTwenty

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
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_eight_prime_list_subset_nine)
open OMA.Erdos1052Z11NearEighthCorePrimeCatalog (near_eighth_core_candidate_mem)
open OMA.Erdos1052Z11NearEighthSourcePrimeCatalog (near_eighth_source_candidate_mem)
open OMA.Erdos1052Z11NearEighthMixedPrimeCatalog (near_eighth_mixed_candidate_mem)
open OMA.Erdos1052Z11Core45EighteenExteriorPrimes (core45_requires_eighteen_exteriors)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361 (farPrefixGate361)
open OMA.Erdos1052Z11NearPrefixAbundanceGate488 (core45_near_prefix_gate488)
open OMA.Erdos1052Z11NearThresholdAfterEight488 (near_eight_threshold_at_twenty)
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

private theorem append_catalog {xs old new : List ℕ} {x : ℕ}
    (hOld : ∀ d ∈ xs.toFinset, d ∈ old) (hSub : ∀ d ∈ old, d ∈ new) (hx : x ∈ new) :
    ∀ d ∈ (xs ++ [x]).toFinset, d ∈ new := by
  intro d hd
  rcases List.mem_append.mp (List.mem_toFinset.mp hd) with hd | hd
  · exact hSub d (hOld d (List.mem_toFinset.mpr hd))
  · obtain rfl := List.mem_singleton.mp hd
    exact hx

private theorem union_prefix_append (D : Finset ℕ) (ys : List ℕ) (x : ℕ) :
    D ∪ (ys ++ [x]).toFinset = insert x (D ∪ ys.toFinset) := by
  ext p
  simp [List.toFinset_append]

private theorem indexed_minima_of_ten_steps {T : Finset ℕ} {c p q r s t u v w z : ℕ}
    (h₀ : ∀ d ∈ T, c ≤ d)
    (h₁ : ∀ d ∈ T \ ([c] : List ℕ).toFinset, p ≤ d)
    (h₂ : ∀ d ∈ T \ ([c, p] : List ℕ).toFinset, q ≤ d)
    (h₃ : ∀ d ∈ T \ ([c, p, q] : List ℕ).toFinset, r ≤ d)
    (h₄ : ∀ d ∈ T \ ([c, p, q, r] : List ℕ).toFinset, s ≤ d)
    (h₅ : ∀ d ∈ T \ ([c, p, q, r, s] : List ℕ).toFinset, t ≤ d)
    (h₆ : ∀ d ∈ T \ ([c, p, q, r, s, t] : List ℕ).toFinset, u ≤ d)
    (h₇ : ∀ d ∈ T \ ([c, p, q, r, s, t, u] : List ℕ).toFinset, v ≤ d)
    (h₈ : ∀ d ∈ T \ ([c, p, q, r, s, t, u, v] : List ℕ).toFinset, w ≤ d)
    (h₉ : ∀ d ∈ T \ ([c, p, q, r, s, t, u, v, w] : List ℕ).toFinset, z ≤ d) :
    let xs := [c, p, q, r, s, t, u, v, w, z]
    ∀ i (hi : i < xs.length), ∀ d ∈ T \ (xs.take i).toFinset, xs[i] ≤ d := by
  intro xs i hi d hd
  have hi' : i < 10 := by simpa [xs] using hi
  interval_cases i
  · exact h₀ d (Finset.mem_sdiff.mp hd).1
  · exact h₁ d hd
  · exact h₂ d hd
  · exact h₃ d hd
  · exact h₄ d hd
  · exact h₅ d hd
  · exact h₆ d hd
  · exact h₇ d hd
  · exact h₈ d hd
  · exact h₉ d hd

/-- With six large exteriors, the close prime and the following nine minima
are small. The first nine entries have the catalogue coverage needed for
the abundance and seed tests. -/
theorem core45_near_ordered_small_minima_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 →
      ∃ p q r s t u v w z : ℕ,
        let xs := [c, p, q, r, s, t, u, v, w, z]
        xs.Pairwise (· < ·) ∧ xs.toFinset ⊆ S ∧
        (∀ i (hi : i < xs.length), ∀ d ∈ T \ (xs.take i).toFinset, xs[i] ≤ d) ∧
        p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
        r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
        t ∈ nearFifthCandidates b c p q r s ∧
        t < 80 * lowerThreshold (nearPrefixProducts b c [p, q, r, s]) + 1 ∧
        t < 22 * 10 ^ 26 ∧ u < 10 ^ 29 ∧ v < 1191 * 10 ^ 27 ∧ w < 301 * 10 ^ 29 ∧ z < 5000001 * 10 ^ 31 ∧
        t ∈ nearFivePrimeList ∧ u ∈ nearSixPrimeList ∧ v ∈ nearSevenPrimeList ∧ w ∈ nearEightPrimeList ∧
        (∀ d ∈ (xs.take 9).toFinset, d ∈ closePrimes ∨ d ∈ nearNinePrimeList) := by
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
      farPrefixGate361 (nearPrefixProducts b c ys) (13 - ys.length) x :=
    core45_near_prefix_gate488 h hS hm4 he4 hb hCore hCount hG hDistinct hSub hx
      (fun p hp => hxMin p (hTailRel ys ▸ (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1, (Finset.mem_sdiff.mp hp).2⟩)))

  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, htRel, htHi, hpMin, hqMin, hrMin, hsMin, htMin⟩ :=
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
  have hUGate : farPrefixGate361 (nearPrefixProducts b c xs₅) 8 u := hGate hDist₅ hSmall₅ huS huMin
  have huShort : u < (2 : ℕ) ^ 96 := lt_of_gate_and_threshold hUGate hThreshold₅ (by decide +kernel)
  have huHi : u < 10 ^ 29 := huShort.trans (by decide +kernel)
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
  have hVGate : farPrefixGate361 (nearPrefixProducts b c xs₆) 7 v := hGate hDist₆ hSmall₆ hvS hvMin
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
  have hWGate : farPrefixGate361 (nearPrefixProducts b c xs₇) 6 w := hGate hDist₇ hSmall₇ hwS hwMin
  have hwHi : w < 301 * 10 ^ 29 := lt_of_gate_and_threshold hWGate hThreshold₇ (by decide +kernel)
  have hvw := lt_next hvMin (union_prefix_append D xs₆ v ▸ hw)
  let xs₈ := xs₇ ++ [w]
  have hSmall₈ : (c :: xs₈).toFinset ⊆ S := hAppendS hSmall₇ hwS
  have hLen₈ : (c :: xs₈).length ≤ 9 := by change 9 ≤ 9; decide
  obtain ⟨z, hzS, hz, hzMin⟩ := hMinSmall xs₈ hSmall₈ hLen₈
  have hzAfter : z ∈ P \ insert w (D ∪ xs₇.toFinset) := by
    rw [← union_prefix_append D xs₇ w]
    exact hz
  have hwz : w < z := lt_next hwMin hzAfter
  let xs : List ℕ := [c, p, q, r, s, t, u, v, w, z]
  have hAll : xs = c :: (xs₈ ++ [z]) := rfl
  have hSmall : xs.toFinset ⊆ S := by
    rw [hAll]
    exact hAppendS (ys := xs₈) hSmall₈ hzS
  have hOrder : xs.Pairwise (· < ·) := by simp [xs]; omega

  have hOrder₈ : xs₈.Pairwise (· < ·) := by
    simp [xs₈, xs₇, xs₆, xs₅]
    omega
  have hDist₈ : (c :: xs₈).Nodup :=
    (show (c :: xs₈).Pairwise (· < ·) by simp [xs₈, xs₇, xs₆, xs₅]; omega).imp ne_of_lt
  have hwAbove := threshold_lt_of_gate hWGate
  have hwFloor := hFloor w (mem_base_tail Finset.subset_union_left hw)
  have hThreshold₈ := near_eight_threshold_at_twenty hP E hm4 he4 hb hc hDP hU₇
    (hEarlyFloor hOuter₇) hw hwMin hpList hqList hrList hsList htList htu huv hvw
    huAbove hvAbove hwAbove hThreshold₆ hThreshold₇ huOld hvOld hOrder₈
    ((by decide : 41000000000000000000 < 58922351164924629223).trans_le hwFloor)
  have hZGate : farPrefixGate361 (nearPrefixProducts b c xs₈) 5 z := hGate hDist₈ hSmall₈ hzS hzMin
  have hzHi : z < 5000001 * 10 ^ 31 := lt_of_gate_and_threshold hZGate hThreshold₈ (by decide +kernel)

  have hCover₅ {x : ℕ} (hx : x ∈ xs₅.toFinset) : x ∈ beforeSixthTable b c :=
    first_five_covered hb hc hpList hqList hrList hsList htList (by simpa [xs₅] using hx)
  have hCat₅ (x : ℕ) (hx : x ∈ xs₅.toFinset) : x ∈ nearFivePrimeList :=
    before_sixth_mem_five hb hc (hCover₅ hx)
  have huShape : NearSixthCataloguedSuccessor b c u := by
    rcases near_grouped_sixth_successor_shape hP E hm4 he4 hb hc hDP hU₅
      (fun x hx => hFloor x (hU₅ hx)) hu huMin huHi with hCoreShape | ⟨a, j, d, ha, hj, hd, hEq⟩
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
  have hCatalogue (x : ℕ) (hx : x ∈ (xs.take 9).toFinset) : x ∈ closePrimes ∨ x ∈ nearNinePrimeList := by
    have hTake : xs.take 9 = c :: xs₈ := rfl
    rw [hTake] at hx
    rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | hxOld
    · exact Or.inl hc
    · exact Or.inr (near_eight_prime_list_subset_nine x (hCat₈ x (List.mem_toFinset.mpr hxOld)))
  have htCat : t ∈ nearFivePrimeList := hCat₅ t (by simp [xs₅])

  have hcMin (d : ℕ) (hd : d ∈ T) : c ≤ d := by
    by_cases hdc : d = c
    · exact hdc.symm.le
    · obtain ⟨hdP, hdC⟩ := Finset.mem_sdiff.mp hd
      exact hcp.le.trans (hpMin d (Finset.mem_sdiff.mpr
        ⟨hdP, fun h => (Finset.mem_insert.mp h).elim hdc hdC⟩))
  have hA₀ : D ∪ ([] : List ℕ).toFinset = D := by simp
  have hA₁ : D ∪ ([p] : List ℕ).toFinset = insert p D :=
    (union_prefix_append D [] p).trans (congrArg (insert p) hA₀)
  have hA₂ : D ∪ ([p, q] : List ℕ).toFinset = insert q (insert p D) :=
    (union_prefix_append D [p] q).trans (congrArg (insert q) hA₁)
  have hA₃ : D ∪ ([p, q, r] : List ℕ).toFinset = insert r (insert q (insert p D)) :=
    (union_prefix_append D [p, q] r).trans (congrArg (insert r) hA₂)
  have hA₄ : D ∪ ([p, q, r, s] : List ℕ).toFinset = insert s (insert r (insert q (insert p D))) :=
    (union_prefix_append D [p, q, r] s).trans (congrArg (insert s) hA₃)
  have hMins : ∀ i (hi : i < xs.length), ∀ d ∈ T \ (xs.take i).toFinset, xs[i] ≤ d :=
    indexed_minima_of_ten_steps hcMin
      (fun d hd => by rw [hTailRel [], hA₀] at hd; exact hpMin d hd)
      (fun d hd => by rw [hTailRel [p], hA₁] at hd; exact hqMin d hd)
      (fun d hd => by rw [hTailRel [p, q], hA₂] at hd; exact hrMin d hd)
      (fun d hd => by rw [hTailRel [p, q, r], hA₃] at hd; exact hsMin d hd)
      (fun d hd => by rw [hTailRel [p, q, r, s], hA₄] at hd; exact htMin d hd)
      (fun d hd => huMin d (hTailRel xs₅ ▸ hd))
      (fun d hd => hvMin d (hTailRel xs₆ ▸ hd))
      (fun d hd => hwMin d (hTailRel xs₇ ▸ hd))
      (fun d hd => hzMin d (hTailRel xs₈ ▸ hd))
  rw [close_fifth_limit_eq] at htRel
  exact ⟨p, q, r, s, t, u, v, w, z, hOrder, hSmall, hMins, hpList, hqList, hrList, hsList, htList,
    htRel, htHi, huHi, hvHi, hwHi, hzHi, htCat, huCat, hvCat, hwCat, hCatalogue⟩

#print axioms core45_near_ordered_small_minima_at_twenty

end OMA.Erdos1052Z11NearOrderedSmallMinimaAtTwenty
