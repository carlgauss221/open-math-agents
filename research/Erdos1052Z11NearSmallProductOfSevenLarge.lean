import Erdos1052Z11PrefixAbundanceGateOfBounds
import Erdos1052Z11NearOrderedSmallMinimaAtTwentyCuts
import Erdos1052Z11NearThresholdAfterEight488
import Erdos1052Z11Core45EighteenExteriorPrimes
import Erdos1052Z11NearGroupedEighthCut
import Erdos1052Z11NearFourLargeAtTwentySmallProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSmallProductOfSevenLarge

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondData (closeSecondLimit)
open OMA.Erdos1052Z11NearSecondChecks (near_second_checks)
open OMA.Erdos1052Z11NearThirdData (closeThirdLimit)
open OMA.Erdos1052Z11NearThirdChecks (near_third_checks)
open OMA.Erdos1052Z11NearFourthExterior (closeFourthLimit)
open OMA.Erdos1052Z11NearFourthThresholds (near_fourth_threshold_bounds)
open OMA.Erdos1052Z11NearFifthCandidateCases (near_fifth_exterior_cases)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_bounds)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearExactTwelveFifthThresholds (near_exact_twelve_fifth_threshold)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases
  (nearExactTwelveSeventhCandidates seventh_catalog_of_successor_shape)
open OMA.Erdos1052Z11NearExactTwelveSeventhSuccessorShapes (near_exact_twelve_seventh_successor_shape)
open OMA.Erdos1052Z11NearSixteenEighthThreshold (near_sixteen_eighth_threshold)
open OMA.Erdos1052Z11NearOrderedSmallMinimaAtTwenty (lt_of_gate_and_threshold threshold_lt_of_gate)
open OMA.Erdos1052Z11Core45EighteenExteriorPrimes (core45_requires_eighteen_exteriors)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361 (farPrefixGate361)
open OMA.Erdos1052Z11PrefixAbundanceGateOfBounds (core45_prefix_gate361_of_exterior_minimum)
open OMA.Erdos1052Z11NearThresholdAfterEight488 (near_eight_threshold_at_twenty)
open private close_mem_exterior near_five_mem_base_tail from Erdos1052Z11NearSevenSmallExteriorProduct
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private near_grouped_sixth_threshold_data from Erdos1052Z11NearGroupedSeventhCut
open private append_exterior_membership from Erdos1052Z11NearGroupedEighthCut
open private remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts
open private lt_next mem_base_tail from Erdos1052Z11ExcludeNearExactSix

set_option maxRecDepth 22000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

private theorem union_prefix_append (D : Finset ℕ) (ys : List ℕ) (x : ℕ) :
    D ∪ (ys ++ [x]).toFinset = insert x (D ∪ ys.toFinset) := by
  ext p
  simp [List.toFinset_append]

/-- At most twenty exteriors and at least seven above the cutoff allow the
first ten close-profile exteriors to be bounded by the same count budget. -/
theorem core45_near_ten_small_prefix_of_seven_large_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → 7 ≤ G.card → ∃ U ⊆ S, U.card = 10 ∧ (∏ x ∈ U, x) ≤ 10 ^ 271 := by
  intro P T S G hCount hGLo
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
  have hBudget : S.card + (G.card - 7) ≤ 13 := by omega
  have hTailRel (ys : List ℕ) : T \ (c :: ys).toFinset = P \ (D ∪ ys.toFinset) := by
    ext p
    simp only [T, C, D, List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_union, not_or, and_assoc, and_left_comm]
  have hMinExterior (ys : List ℕ) (hSub : (c :: ys).toFinset ⊆ S)
      (hLen : (c :: ys).length ≤ 9) :
      ∃ x ∈ T \ (c :: ys).toFinset, x ∈ P \ (D ∪ ys.toFinset) ∧
        ∀ p ∈ P \ (D ∪ ys.toFinset), x ≤ p := by
    let Q := T \ (c :: ys).toFinset
    have hSize := Finset.card_sdiff_add_card_eq_card (hSub.trans (Finset.filter_subset _ _))
    have hYS := (List.toFinset_card_le (c :: ys)).trans hLen
    have hQ : Q.Nonempty := Finset.card_pos.mp (by change 0 < (T \ (c :: ys).toFinset).card; omega)
    let x := Q.min' hQ
    have hx : x ∈ Q := Q.min'_mem hQ
    refine ⟨x, hx, hTailRel ys ▸ hx, fun p hp => Q.min'_le p ?_⟩
    change p ∈ T \ (c :: ys).toFinset
    exact (hTailRel ys).symm ▸ hp
  have hSmallOfBound {ys : List ℕ} {x : ℕ} (hx : x ∈ T \ (c :: ys).toFinset)
      (hHi : x ≤ 10 ^ 45) : x ∈ S \ (c :: ys).toFinset := by
    obtain ⟨hxT, hxOut⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxT, hHi⟩, hxOut⟩
  have hAppendS {ys : List ℕ} {x : ℕ} (hSub : (c :: ys).toFinset ⊆ S)
      (hx : x ∈ S \ (c :: ys).toFinset) : (c :: (ys ++ [x])).toFinset ⊆ S := by
    intro p hp
    rcases List.mem_append.mp (show p ∈ (c :: ys) ++ [x] from List.mem_toFinset.mp hp) with hOld | hNew
    · exact hSub (List.mem_toFinset.mpr hOld)
    · obtain rfl := List.mem_singleton.mp hNew
      exact (Finset.mem_sdiff.mp hx).1
  have hGate {ys : List ℕ} {x : ℕ} (hDistinct : (c :: ys).Nodup)
      (hSub : (c :: ys).toFinset ⊆ S) (hx : x ∈ T \ (c :: ys).toFinset)
      (hxMin : ∀ p ∈ P \ (D ∪ ys.toFinset), x ≤ p) :
      farPrefixGate361 (nearPrefixProducts b c ys) (12 - ys.length) x := by
    have hGate := core45_prefix_gate361_of_exterior_minimum (smallCap := 13)
      h hS hm4 he4 hb hCore hBudget hDistinct hSub hx
      (fun p hp => hxMin p (hTailRel ys ▸ hp))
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

  obtain ⟨u, huT, hu, huMin⟩ := hMinExterior xs₅ hSmall₅ (by change 6 ≤ 9; decide)
  have hUGate : farPrefixGate361 (nearPrefixProducts b c xs₅) 7 u := hGate hDist₅ hSmall₅ huT huMin
  have huHi : u < 57 * 10 ^ 27 := lt_of_gate_and_threshold hUGate hThreshold₅ (by decide +kernel)
  have huS := hSmallOfBound huT (huHi.le.trans (by decide +kernel))
  have hA₅Insert : D ∪ xs₅.toFinset = insert t (insert s (insert r (insert q (insert p D)))) := by
    ext x
    simp [xs₅, or_left_comm]
  have htu := lt_next htMin (hA₅Insert ▸ hu)
  obtain ⟨huAbove, hThreshold₆, huOld⟩ := near_grouped_sixth_threshold_data
    h hS hm4 he4 hb hCore hc hcD hp hq hr hs ht hu hpList hqList hrList hsList htList
    hpq hqr hrs hst htu hpMin huMin
  let xs₆ := xs₅ ++ [u]
  have hOuter₆ : ∀ x ∈ xs₆, x ∈ P \ D := append_exterior_membership hOuter₅ hu
  have hU₆ : xs₆.toFinset ⊆ P \ D := fun x hx => hOuter₆ x (List.mem_toFinset.mp hx)
  have hSmall₆ : (c :: xs₆).toFinset ⊆ S := hAppendS hSmall₅ huS
  have hDist₆ : (c :: xs₆).Nodup := (show (c :: xs₆).Pairwise (· < ·) by simp [xs₆, xs₅]; omega).imp ne_of_lt
  obtain ⟨v, hvT, hv, hvMin⟩ := hMinExterior xs₆ hSmall₆ (by change 7 ≤ 9; decide)
  have hVGate : farPrefixGate361 (nearPrefixProducts b c xs₆) 6 v := hGate hDist₆ hSmall₆ hvT hvMin
  have hvHi : v < 1021 * 10 ^ 27 := lt_of_gate_and_threshold hVGate hThreshold₆ (by decide +kernel)
  have hvS := hSmallOfBound hvT (hvHi.le.trans (by decide +kernel))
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
  obtain ⟨w, hwT, hw, hwMin⟩ := hMinExterior xs₇ hSmall₇ (by change 8 ≤ 9; decide)
  have hWGate : farPrefixGate361 (nearPrefixProducts b c xs₇) 5 w := hGate hDist₇ hSmall₇ hwT hwMin
  have hwHi : w < 251 * 10 ^ 29 := lt_of_gate_and_threshold hWGate hThreshold₇ (by decide +kernel)
  have hwS := hSmallOfBound hwT (hwHi.le.trans (by decide +kernel))
  have hvw := lt_next hvMin (union_prefix_append D xs₆ v ▸ hw)
  let xs₈ := xs₇ ++ [w]
  have hSmall₈ : (c :: xs₈).toFinset ⊆ S := hAppendS hSmall₇ hwS
  have hLen₈ : (c :: xs₈).length ≤ 9 := by change 9 ≤ 9; decide
  obtain ⟨z, hzT, hz, hzMin⟩ := hMinExterior xs₈ hSmall₈ hLen₈
  have hzAfter : z ∈ P \ insert w (D ∪ xs₇.toFinset) := by
    rw [← union_prefix_append D xs₇ w]
    exact hz
  have hwz : w < z := lt_next hwMin hzAfter
  let xs : List ℕ := [c, p, q, r, s, t, u, v, w, z]
  have hAll : xs = c :: (xs₈ ++ [z]) := rfl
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
  have hZGate : farPrefixGate361 (nearPrefixProducts b c xs₈) 4 z := hGate hDist₈ hSmall₈ hzT hzMin
  have hzHi : z < 4000001 * 10 ^ 31 := lt_of_gate_and_threshold hZGate hThreshold₈ (by decide +kernel)
  have hzS := hSmallOfBound hzT (hzHi.le.trans (by decide +kernel))
  have hSmall : xs.toFinset ⊆ S := by
    rw [hAll]
    exact hAppendS (ys := xs₈) hSmall₈ hzS


  have hcCap : c ≤ 41 * 10 ^ 18 := hcHi.trans (by decide +kernel)
  have hpHi : p ≤ 3011361496229313396223 :=
    (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      ∀ p ∈ nearMinimumCandidates b c, p ≤ 3011361496229313396223) b hb c hc p hpList
  have hqCut : q < closeSecondLimit b c p := (Finset.mem_filter.mp hqList).2.2.2.1
  have hqHi : q < 531 * 10 ^ 21 := hqCut.trans_le (near_second_checks hb hc hpList).2.1
  have hrCut : r < closeThirdLimit b c p q := (Finset.mem_filter.mp hrList).2.2.2.1
  have hrHi : r < 302 * 10 ^ 22 := hrCut.trans_le (near_third_checks hb hc hpList hqList).2.1
  have hsCut : s < closeFourthLimit b c p q r := (Finset.mem_filter.mp hsList).2.2.2.1
  have hsHi : s < 94 * 10 ^ 24 := hsCut.trans_le (calc
    closeFourthLimit b c p q r ≤ 72 * (125 * 10 ^ 22) + 1 :=
      Nat.add_le_add_right
        (Nat.mul_le_mul_left 72 (near_fourth_threshold_bounds hb hc hpList hqList hrList).2.2.2) 1
    _ ≤ _ := by decide +kernel)
  have hSix : ([c,p,q,r,s,t] : List ℕ).prod ≤ 10 ^ 143 := by
    simp only [List.prod_cons, List.prod_nil, mul_one]
    calc
      _ ≤ (41 * 10 ^ 18) * (3011361496229313396223 * ((531 * 10 ^ 21) *
          ((302 * 10 ^ 22) * ((94 * 10 ^ 24) * (22 * 10 ^ 26))))) :=
        Nat.mul_le_mul hcCap (Nat.mul_le_mul hpHi (Nat.mul_le_mul hqHi.le
          (Nat.mul_le_mul hrHi.le (Nat.mul_le_mul hsHi.le htHi.le))))
      _ ≤ _ := by decide +kernel
  let U := xs.toFinset
  have hUNodup := hOrder.imp ne_of_lt
  have hUS : U ⊆ S := hSmall
  have hUCard : U.card = 10 := (List.toFinset_card_of_nodup hUNodup).trans rfl
  have hUProd : (∏ x ∈ U, x) ≤ 10 ^ 271 := by
    change (∏ x ∈ xs.toFinset, x) ≤ 10 ^ 271
    rw [List.prod_toFinset _ hUNodup]
    change (([c,p,q,r,s,t] : List ℕ) ++ [u,v,w,z]).prod ≤ 10 ^ 271
    rw [List.prod_append]
    have hFour : ([u,v,w,z] : List ℕ).prod ≤
        (57 * 10 ^ 27) * ((1021 * 10 ^ 27) * ((251 * 10 ^ 29) * (4000001 * 10 ^ 31))) := by
      simp only [List.prod_cons, List.prod_nil, mul_one]
      exact Nat.mul_le_mul huHi.le (Nat.mul_le_mul hvHi.le (Nat.mul_le_mul hwHi.le hzHi.le))
    exact (Nat.mul_le_mul hSix hFour).trans (by decide +kernel)
  exact ⟨U, hUS, hUCard, hUProd⟩

/-- The ten bounded minima give the small-product bound in the seven- and
eight-large profiles. -/
theorem core45_near_small_product_at_twenty_of_large_count {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → 7 ≤ G.card → G.card ≤ 8 →
      (∏ x ∈ S, x) ≤ 10 ^ (45 * (20 - G.card - 10) + 271) := by
  intro P T S G hCount hGLo _
  obtain ⟨U, hUS, hUCard, hUProd⟩ :=
    core45_near_ten_small_prefix_of_seven_large_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hGLo
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun x => x ≤ (10 : ℕ) ^ 45)
  change U ⊆ S at hUS
  have hRemainCard : (S \ U).card ≤ 20 - G.card - 10 := by
    rw [Finset.card_sdiff_of_subset hUS, hUCard]
    omega
  have hRemainProd : (∏ x ∈ S \ U, x) ≤ 10 ^ (45 * (20 - G.card - 10)) := calc
    _ ≤ ∏ _x ∈ S \ U, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod' fun _x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
    _ = 10 ^ (45 * (S \ U).card) := by rw [Finset.prod_const, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rw [← Finset.prod_sdiff hUS]
  calc
    _ ≤ 10 ^ (45 * (20 - G.card - 10)) * 10 ^ 271 := Nat.mul_le_mul hRemainProd hUProd
    _ = _ := (pow_add (10 : ℕ) _ _).symm

/-- The ten small minima in a close profile leave at most three small
exteriors above them when seven exteriors exceed the cutoff. -/
theorem core45_near_small_product_of_seven_large_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 7 → (∏ x ∈ S, x) ≤ 10 ^ 406 := by
  intro P T S G hCount hG
  have hBound := core45_near_small_product_at_twenty_of_large_count
    h hS hm4 he4 hb hCore hc hcD hCount hG.ge (show G.card ≤ 8 by omega)
  change (∏ x ∈ S, x) ≤ 10 ^ (45 * (20 - G.card - 10) + 271) at hBound
  simpa only [hG] using hBound

#print axioms core45_near_ten_small_prefix_of_seven_large_at_twenty
#print axioms core45_near_small_product_at_twenty_of_large_count
#print axioms core45_near_small_product_of_seven_large_at_twenty

end OMA.Erdos1052Z11NearSmallProductOfSevenLarge
