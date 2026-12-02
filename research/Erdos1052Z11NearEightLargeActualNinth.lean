import Erdos1052Z11NearEighteenTenSmall
import Erdos1052Z11NearEightLargeGap
import Erdos1052Z11NearFiveCandidateSupport
import Erdos1052Z11NearUpToFifthPrimeCatalog
import Erdos1052Z11NearGroupedSixthSuccessorShapes
import Erdos1052Z11NearGroupedSixthCoreMultipliers
import Erdos1052Z11NearSixthCorePrimeCatalog
import Erdos1052Z11NearSixthSourcePrimeCatalog
import Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes
import Erdos1052Z11NearSeventhCorePrimeCatalog
import Erdos1052Z11NearSeventhSourcePrimeCatalog
import Erdos1052Z11NearSeventhMixedPrimeCatalog
import Erdos1052Z11NearEighthCorePrimeCatalog
import Erdos1052Z11NearEighthSourcePrimeCatalog
import Erdos1052Z11NearEighthMixedPrimeCatalog
import Erdos1052Z11NearNinthCorePrimeCatalog
import Erdos1052Z11NearNinthSourcePrimeCatalog
import Erdos1052Z11NearNinthMixedPrimeCatalog
import Erdos1052Z11NearSquareModulusGate
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEightLargeActualNinth

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenTenSmall (core45_near_eighteen_effective_tail_cap core45_near_eighteen_large_and_small)
open OMA.Erdos1052Z11NearEffectiveTailCap (NearEffectiveTailCap)
open OMA.Erdos1052Z11NearFourteenNinthCut
  (NearFourteenEightCatalogs near_fourteen_ninth_cut_with_catalogs_of_tail_cap)
open OMA.Erdos1052Z11NearFourteenTenSmallExteriors (near_prefix_in_original_exterior)
open OMA.Erdos1052Z11NearTenPrefixBudget (near_ten_prefix_budget)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearFourBounds (threshold_lt_of_balance)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11NearEightLargeGap (core45_raw_gap_lt_sixteen_of_eight_large)
open OMA.Erdos1052Z11NearFiveCandidateSupport
  (nearFirstFourCandidateList near_first_four_candidate_mem near_fifth_candidate_core_or_source)
open OMA.Erdos1052Z11NearUpToFifthPrimeCatalog
  (near_five_first_four_mem near_five_fifth_core_mem near_five_fifth_source_mem)
open OMA.Erdos1052Z11NearSixthNestedParentData (near_nested_parent_mem)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes
  (near_first_candidate_floor near_grouped_sixth_successor_shape)
open OMA.Erdos1052Z11NearGroupedSixthCoreMultipliers (near_grouped_sixth_core_multiplier_mem)
open OMA.Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes
  (near_sixteen_seventh_successor_shape near_sixteen_eighth_successor_shape near_sixteen_ninth_successor_shape)
open OMA.Erdos1052Z11NearSixCatalogData (nearFivePrimeList nearSixPrimeList near_five_prime_list_subset_six)
open OMA.Erdos1052Z11NearSevenCatalogData (nearSevenPrimeList near_six_prime_list_subset_seven)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeList near_seven_prime_list_subset_eight)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList near_eight_prime_list_subset_nine)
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
open OMA.Erdos1052Z11NearSquareModulusGate
  (squareEighthModulus squareEighthModuloCheck square_seventh_modulo_of_minimum square_eighth_modulo_of_minimum)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private prefix_insert_union from Erdos1052Z11NearFourteenElevenSmall

set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

/-- An entry before the last certified minimum is itself the minimum after
removing its preceding entries. -/
private theorem minimum_of_ordered_prefix {P C : Finset ℕ} {before after : List ℕ} {x z : ℕ}
    (hOuter : ∀ a ∈ before ++ (x :: (after ++ [z])), a ∈ P \ C)
    (hOrder : (before ++ (x :: (after ++ [z]))).Pairwise (· < ·))
    (hzMin : ∀ a ∈ P \ (C ∪ (before ++ x :: after).toFinset), z ≤ a) :
    x ∈ P \ (C ∪ before.toFinset) ∧ ∀ a ∈ P \ (C ∪ before.toFinset), x ≤ a := by
  have hOrderParts := List.pairwise_append.mp hOrder
  have hxIn : x ∈ x :: (after ++ [z]) := List.mem_cons_self ..
  obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp (hOuter x (List.mem_append_right before hxIn))
  have hxFresh : x ∉ before.toFinset := fun hx =>
    (lt_irrefl x) (hOrderParts.2.2 x (List.mem_toFinset.mp hx) x hxIn)
  refine ⟨Finset.mem_sdiff.mpr ⟨hxP, fun hx => (Finset.mem_union.mp hx).elim hxC hxFresh⟩, ?_⟩
  intro a ha
  obtain ⟨haP, haOut⟩ := Finset.mem_sdiff.mp ha
  have hLater := (List.pairwise_cons.mp hOrderParts.2.1).1
  by_cases haList : a ∈ before ++ x :: after
  · rcases List.mem_append.mp haList with haBefore | haAfter
    · exact (haOut (Finset.mem_union_right _ (List.mem_toFinset.mpr haBefore))).elim
    · rcases List.mem_cons.mp haAfter with rfl | haLater
      · exact le_rfl
      · exact (hLater a (List.mem_append_left [z] haLater)).le
  · have hxz := hLater z (List.mem_append_right after (by simp))
    have haC : a ∉ C := fun hx => haOut (Finset.mem_union_left _ hx)
    exact hxz.le.trans (hzMin a (Finset.mem_sdiff.mpr ⟨haP,
      fun hx => (Finset.mem_union.mp hx).elim haC (fun hy => haList (List.mem_toFinset.mp hy))⟩))

private theorem catalog_append_singleton {xs old new : List ℕ} {x : ℕ}
    (hKnown : ∀ d ∈ xs.toFinset, d ∈ old) (hInclude : ∀ d ∈ old, d ∈ new)
    (hx : x ∈ new) : ∀ d ∈ (xs ++ [x]).toFinset, d ∈ new := by
  intro d hd
  rcases List.mem_append.mp (List.mem_toFinset.mp hd) with hEarlier | hLast
  · exact hInclude d (hKnown d (List.mem_toFinset.mpr hEarlier))
  · exact (List.mem_singleton.mp hLast).symm ▸ hx

/-- The ordered ninth-prime data from a close-profile tail bound. -/
theorem core45_near_actual_ninth_of_tail_cap {n b c k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    T.card ≤ k → insert c C ⊆ P → NearEffectiveTailCap P (insert c C) →
    ∃ p q r s t u v w z : ℕ,
      let xs : List ℕ := [p,q,r,s,t,u,v,w]
      let R8 := nearPrefixProducts b c xs
      let U := ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset
      NearFourteenEightCatalogs b c p q r s t u v w ∧
      (∀ x ∈ [p,q,r,s,t,u,v,w,z], x ∈ P \ insert c C) ∧
      ([p,q,r,s,t,u,v,w,z] : List ℕ).Pairwise (· < ·) ∧
      0 < R8.2 ∧ z ∈ nearNinePrimeTree.toList ∧ 0 < w ∧ w < z ∧
      lowerThreshold R8 < z ∧
      lowerThreshold R8 ≤ 10 ^ 37 ∧ z < 3 * 10 ^ 37 + 7 ∧
      u < 481 * 10 ^ 26 ∧ w < 201 * 10 ^ 29 ∧
      squareEighthModuloCheck (squareEighthModulus b c ([p,q,r,s,t,u] : List ℕ).toFinset) v = true ∧
      squareEighthModuloCheck (squareEighthModulus b c ([p,q,r,s,t,u,v] : List ℕ).toFinset) w = true ∧
      U ⊆ T ∧ U.card = 10 ∧ c ∈ U ∧ (∀ a ∈ U, a < 10 ^ 39) ∧
      (∀ a ∈ U, a ∈ closePrimes ∨ a ∈ nearNinePrimeList) ∧
      (∏ a ∈ C ∪ U, W a) = ((R8.1 : ℚ) / R8.2) * W z := by
  intro P C T hCount hDP hTail
  let C' := insert c C
  obtain ⟨p,q,r,s,t,u,v,w,z,hOuter,hOrder,hzOut,hzMin,hT8,
    hpHi,hqHi,hrHi,hsHi,htHi,huHi,hvHi,hwHi,hzHi,hCat⟩ :=
    near_fourteen_ninth_cut_with_catalogs_of_tail_cap h hS hm4 he4 hb hCore hc hcD hCount hDP hTail
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  change C' ⊆ P at hDP
  let xs : List ℕ := [p,q,r,s,t,u,v,w]
  let U₅ := ([p,q,r,s,t] : List ℕ).toFinset
  let U₆ := ([p,q,r,s,t,u] : List ℕ).toFinset
  let U₇ := ([p,q,r,s,t,u,v] : List ℕ).toFinset
  let U₈ := xs.toFinset
  let D := C' ∪ U₈
  let R8 := nearPrefixProducts b c xs
  let L : ℕ := 58922351164924629223
  have hpLo : L ≤ p := near_first_candidate_floor hb hc hCat.first
  have hFloor (a : ℕ) (ha : a ∈ ([p,q,r,s,t,u,v,w,z] : List ℕ)) : L ≤ a := by
    rcases List.mem_cons.mp ha with rfl | hAfter
    · exact hpLo
    · exact hpLo.trans ((List.pairwise_cons.mp hOrder).1 a hAfter).le
  have hPrime (a : ℕ) (ha : a ∈ ([p,q,r,s,t,u,v,w,z] : List ℕ)) : a.Prime :=
    (hP a (Finset.mem_sdiff.mp (hOuter a ha)).1).1
  have hPrefix {earlier later : List ℕ}
      (hList : earlier ++ later = [p,q,r,s,t,u,v,w,z]) :
      earlier.toFinset ⊆ P \ C' ∧ ∀ a ∈ earlier.toFinset, L ≤ a := by
    have hMember (a : ℕ) (ha : a ∈ earlier.toFinset) : a ∈ ([p,q,r,s,t,u,v,w,z] : List ℕ) :=
      hList ▸ List.mem_append_left later (List.mem_toFinset.mp ha)
    exact ⟨fun a ha => hOuter a (hMember a ha), fun a ha => hFloor a (hMember a ha)⟩
  obtain ⟨hU₅, hU₅Floor⟩ := hPrefix (earlier := [p,q,r,s,t]) (later := [u,v,w,z]) rfl
  obtain ⟨hU₆, hU₆Floor⟩ := hPrefix (earlier := [p,q,r,s,t,u]) (later := [v,w,z]) rfl
  obtain ⟨hU₇, hU₇Floor⟩ := hPrefix (earlier := [p,q,r,s,t,u,v]) (later := [w,z]) rfl
  obtain ⟨hU₈, hU₈Floor⟩ := hPrefix (earlier := xs) (later := [z]) rfl
  have hFloorWeak (a : ℕ) (ha : L ≤ a) : 41000000000000000000 ≤ a :=
    (by decide : 41000000000000000000 ≤ L).trans ha
  have hFourCatalog {d : ℕ} (hd : d ∈ ([p,q,r,s] : List ℕ)) : d ∈ nearFirstFourCandidateList b c := by
    obtain ⟨hpFour, hqFour, hrFour, hsFour⟩ :=
      near_first_four_candidate_mem hCat.first hCat.second hCat.third hCat.fourth
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hpFour
    · exact hqFour
    · exact hrFour
    · exact hsFour
  have htCatalog : t ∈ nearFivePrimeList := by
    rcases near_fifth_candidate_core_or_source hCat.fifth with hCoreLo | hCoreHi |
        ⟨d, hd, a, j, ha, hj, hShape⟩
    · apply near_five_first_four_mem hb hc
      simp only [nearFirstFourCandidateList, List.mem_append, hCoreLo, or_true, true_or]
    · exact near_five_fifth_core_mem hb hc hCoreHi
    · exact near_five_fifth_source_mem (hPrime t (by simp)) (hFloor t (by simp))
        (htHi.trans (by decide)) (near_nested_parent_mem hb hc (hFourCatalog hd)) ha hj hShape
  have hFiveCatalog : ∀ d ∈ U₅, d ∈ nearFivePrimeList :=
    catalog_append_singleton (xs := [p,q,r,s]) (old := nearFirstFourCandidateList b c)
      (fun _ hd => hFourCatalog (List.mem_toFinset.mp hd))
      (fun _ hd => near_five_first_four_mem hb hc hd) htCatalog
  have huCatalog : u ∈ nearSixPrimeList := by
    obtain ⟨huOut, huMin⟩ := minimum_of_ordered_prefix
      (before := [p,q,r,s,t]) (after := [v,w]) (x := u) (z := z) hOuter hOrder hzMin
    have huCut : u < 10 ^ 29 := huHi.trans (by decide)
    rcases near_grouped_sixth_successor_shape hP hBalance hm4 he4 hb hc hDP hU₅ hU₅Floor
        huOut huMin huCut with
      ⟨a, j, F, ha, hj, hF, hCard, hShape⟩ | ⟨a, j, d, ha, hj, hd, hShape⟩
    · have hTwo : 2 ≤ (2 : ℕ) ^ a * 11 ^ j := by
        have hA : 2 ≤ (2 : ℕ) ^ a := by
          simpa only [pow_one] using Nat.pow_le_pow_right Nat.zero_lt_two ha
        exact hA.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
      have hFit : 2 * (∏ d ∈ F, d) ≤ 10 ^ 29 := calc
        _ ≤ 2 ^ a * 11 ^ j * (∏ d ∈ F, d) := Nat.mul_le_mul_right _ hTwo
        _ = u + 1 := hShape.symm
        _ ≤ _ := Nat.succ_le_of_lt huCut
      exact near_sixth_core_candidate_mem hb hc (hPrime u (by simp)) (hFloor u (by simp)) huCut ha hj
        (near_grouped_sixth_core_multiplier_mem hb hc hF hCard hFit) hShape
    · exact near_sixth_source_candidate_mem (hPrime u (by simp)) (hFloor u (by simp)) huCut
        (hFiveCatalog d hd) ha hj hShape
  have hSixCatalog : ∀ d ∈ U₆, d ∈ nearSixPrimeList :=
    catalog_append_singleton (xs := [p,q,r,s,t]) hFiveCatalog near_five_prime_list_subset_six huCatalog
  obtain ⟨hvOut, hvMin⟩ := minimum_of_ordered_prefix
    (before := [p,q,r,s,t,u]) (after := [w]) (x := v) (z := z) hOuter hOrder hzMin
  have hvCatalog : v ∈ nearSevenPrimeList := by
    have hvCut : v < 1191 * 10 ^ 27 := hvHi.trans (by decide)
    have hvPrime := hPrime v (by simp)
    have hvLo := hFloor v (by simp)
    rcases near_sixteen_seventh_successor_shape hP hBalance hm4 he4 hb hc hDP hU₆
        (fun d hd => hFloorWeak d (hU₆Floor d hd)) hvOut hvMin hvCut with
      ⟨a,j,F,ha,_,hj,hF,hCard,hShape⟩ | ⟨a,j,d,ha,_,hj,hd,hShape⟩ |
      ⟨a,j,d,f,ha,_,hj,hd,hf,hfHi,hShape⟩
    · exact near_seventh_core_candidate_mem hb hc hvPrime hvLo hvCut ha hj hF hCard hShape
    · exact near_seventh_source_candidate_mem hvPrime hvLo hvCut (hSixCatalog d hd) ha hj hShape
    · exact near_seventh_mixed_candidate_mem hb hc hvPrime hvLo hvCut (hSixCatalog d hd)
        hf hfHi ha hj hShape
  have hSevenCatalog : ∀ d ∈ U₇, d ∈ nearSevenPrimeList :=
    catalog_append_singleton (xs := [p,q,r,s,t,u]) hSixCatalog near_six_prime_list_subset_seven hvCatalog
  obtain ⟨hwOut, hwMin⟩ := minimum_of_ordered_prefix
    (before := [p,q,r,s,t,u,v]) (after := []) (x := w) (z := z) hOuter hOrder hzMin
  have hwCatalog : w ∈ nearEightPrimeList := by
    have hwCut : w < 301 * 10 ^ 29 := hwHi.trans (by decide)
    have hwPrime := hPrime w (by simp)
    have hwLo := hFloor w (by simp)
    rcases near_sixteen_eighth_successor_shape hP hBalance hm4 he4 hb hc hDP hU₇
        (fun d hd => hFloorWeak d (hU₇Floor d hd)) hwOut hwMin hwCut with
      ⟨a,j,F,ha,_,hj,hF,hCard,hShape⟩ | ⟨a,j,d,ha,_,hj,hd,hShape⟩ |
      ⟨a,j,d,f,ha,_,hj,hd,hf,hfHi,hShape⟩
    · exact near_eighth_core_candidate_mem hb hc hwPrime hwLo hwCut ha hj hF hCard hShape
    · exact near_eighth_source_candidate_mem hwPrime hwLo hwCut (hSevenCatalog d hd) ha hj hShape
    · exact near_eighth_mixed_candidate_mem hb hc hwPrime hwLo hwCut (hSevenCatalog d hd)
        hf hfHi ha hj hShape
  have hEightCatalog : ∀ d ∈ U₈, d ∈ nearEightPrimeList :=
    catalog_append_singleton (xs := [p,q,r,s,t,u,v]) hSevenCatalog near_seven_prime_list_subset_eight hwCatalog
  have hzCatalog : z ∈ nearNinePrimeList := by
    have hzPrime := hPrime z (by simp)
    have hzLo := hFloor z (by simp)
    have hzFit : z < 5 * 10 ^ 37 + 15 := hzHi.trans (by decide)
    rcases near_sixteen_ninth_successor_shape hP hBalance hm4 he4 hb hc hDP hU₈
        (fun d hd => hFloorWeak d (hU₈Floor d hd)) hzOut hzMin (hzHi.trans (by decide)) with
      ⟨a,j,F,ha,_,hj,hF,hCard,hShape⟩ | ⟨a,j,d,ha,_,hj,hd,hShape⟩ |
      ⟨a,j,d,f,ha,_,hj,hd,hf,hfHi,hShape⟩
    · exact near_ninth_core_candidate_mem hb hc hzPrime hzLo hzFit ha hj hF hCard hShape
    · exact near_ninth_source_candidate_mem hzPrime hzLo hzFit (hEightCatalog d hd) ha hj hShape
    · exact near_ninth_mixed_candidate_mem hb hc hzPrime hzLo hzFit (hEightCatalog d hd)
        hf hfHi ha hj hShape
  have hNodup : (xs ++ [z]).Nodup := hOrder.imp ne_of_lt
  have hOut8 (a : ℕ) (ha : a ∈ xs) : a ∈ P \ C' := hOuter a (List.mem_append_left [z] ha)
  obtain ⟨hDen8, hWeight⟩ := near_prefix_products_data hP hb hc hDP (List.nodup_append'.mp hNodup).1 hOut8
  change 0 < R8.2 at hDen8
  change (∏ a ∈ D, W a) = (R8.1 : ℚ) / R8.2 at hWeight
  have hPrefixP : D ⊆ P := Finset.union_subset hDP (fun a ha => (Finset.mem_sdiff.mp (hU₈ ha)).1)
  have hzAbove : lowerThreshold R8 < z := threshold_lt_of_balance hPrefixP hzOut
    (hPrime z (by simp)).pos hDen8 hWeight (abundance_eq_of_balance hP hBalance)
  let U := ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset
  obtain ⟨hDistinct, hU⟩ := near_prefix_in_original_exterior hb hc
    (hDP (Finset.mem_insert_self c C)) hNodup hOuter
  obtain ⟨hUCard, hSmall, _, _⟩ :=
    near_ten_prefix_budget hDistinct hc hpHi hqHi hrHi hsHi htHi huHi hvHi hwHi hzHi
  have hUForm : U = insert c (U₈ ∪ {z}) := by
    change (c :: (xs ++ [z])).toFinset = _
    rw [List.toFinset_cons, List.toFinset_append, show ([z] : List ℕ).toFinset = {z} from by simp]
  have hUnion : insert z D = C ∪ U := by
    rw [hUForm]
    exact prefix_insert_union C U₈ c z
  have hRatio : (∏ a ∈ C ∪ U, W a) = ((R8.1 : ℚ) / R8.2) * W z := by
    rw [← hUnion, Finset.prod_insert (Finset.mem_sdiff.mp hzOut).2, hWeight, mul_comm]
  have hUCatalog : ∀ a ∈ U, a ∈ closePrimes ∨ a ∈ nearNinePrimeList := by
    intro a ha
    rw [hUForm] at ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Or.inl hc
    · rcases Finset.mem_union.mp ha with hEarlier | hLast
      · exact Or.inr (near_eight_prime_list_subset_nine a (hEightCatalog a hEarlier))
      · exact Or.inr (Finset.mem_singleton.mp hLast ▸ hzCatalog)
  have hwPos := (hPrime w (by simp)).pos
  have hwz : w < z := by
    have hLast := hOrder.sublist (List.sublist_append_right [p,q,r,s,t,u,v] [w,z])
    simpa using hLast
  have hNo11 : 11 ∉ P := by simp [P]
  have hModV := square_seventh_modulo_of_minimum hP hBalance hNo11 hm4 he4 hb hc hDP hU₆
    (fun d hd => hFloorWeak d (hU₆Floor d hd)) hvOut hvMin hvHi
  have hModW := square_eighth_modulo_of_minimum hP hBalance hNo11 hm4 he4 hb hc hDP hU₇
    (fun d hd => hFloorWeak d (hU₇Floor d hd)) hwOut hwMin hwHi
  exact ⟨p,q,r,s,t,u,v,w,z,hCat,hOuter,hOrder,hDen8,hzCatalog,hwPos,hwz,hzAbove,
    hT8,hzHi,huHi,hwHi,hModV,hModW,hU,hUCard,by simp,hSmall,hUCatalog,hRatio⟩

/-- The ordered ninth prime and its predecessors belong to the established
successor catalogs. With eight large exteriors, the remaining raw gap is small. -/
theorem core45_near_eight_large_actual_ninth {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card = 8 → ∃ p q r s t u v w z : ℕ,
      let xs : List ℕ := [p,q,r,s,t,u,v,w]
      let R8 := nearPrefixProducts b c xs
      NearFourteenEightCatalogs b c p q r s t u v w ∧
      (∀ x ∈ [p,q,r,s,t,u,v,w,z], x ∈ P \ insert c C) ∧
      ([p,q,r,s,t,u,v,w,z] : List ℕ).Pairwise (· < ·) ∧
      0 < R8.2 ∧ z ∈ nearNinePrimeTree.toList ∧ 0 < w ∧ w < z ∧
      lowerThreshold R8 < z ∧
      2 - (((R8.1 : ℚ) / R8.2) * W z) < (16 : ℚ) / 10 ^ 45 ∧
      lowerThreshold R8 ≤ 10 ^ 37 ∧ z < 3 * 10 ^ 37 + 7 ∧
      u < 481 * 10 ^ 26 ∧ w < 201 * 10 ^ 29 ∧
      squareEighthModuloCheck (squareEighthModulus b c ([p,q,r,s,t,u] : List ℕ).toFinset) v = true ∧
      squareEighthModuloCheck (squareEighthModulus b c ([p,q,r,s,t,u,v] : List ℕ).toFinset) w = true := by
  intro P C T G hCount hG
  obtain ⟨hDP, hTail⟩ := core45_near_eighteen_effective_tail_cap h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨p,q,r,s,t,u,v,w,z,hCat,hOuter,hOrder,hDen8,hzCatalog,hwPos,hwz,hzAbove,
    hT8,hzHi,huHi,hwHi,hModV,hModW,hU,hUCard,_,hSmall,_,hRatio⟩ :=
    core45_near_actual_ninth_of_tail_cap h hS hm4 he4 hb hCore hc hcD hCount hDP hTail
  have hGap := core45_raw_gap_lt_sixteen_of_eight_large h hS hm4 he4 hb hCore hCount hG hU hUCard
    (fun a ha => (hSmall a ha).le.trans (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 45))
  rw [hRatio] at hGap
  exact ⟨p,q,r,s,t,u,v,w,z,hCat,hOuter,hOrder,hDen8,hzCatalog,hwPos,hwz,hzAbove,hGap,
    hT8,hzHi,huHi,hwHi,hModV,hModW⟩

/-- The ten small exteriors consist of the close prime and nine primes from
the established successor catalog. -/
theorem core45_near_eighteen_ten_small_catalog {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → ∃ U ⊆ T, U.card = 10 ∧ c ∈ U ∧
      (∀ p ∈ U, p < 10 ^ 39) ∧ (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) := by
  intro P T hCount
  obtain ⟨hDP, hTail⟩ := core45_near_eighteen_effective_tail_cap h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨p,q,r,s,t,u,v,w,z,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hU,hUCard,hcU,hSmall,hCatalog,_⟩ :=
    core45_near_actual_ninth_of_tail_cap h hS hm4 he4 hb hCore hc hcD hCount hDP hTail
  exact ⟨([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset,hU,hUCard,hcU,hSmall,hCatalog⟩

/-- With seven large exteriors, the one remaining small exterior is the
least exterior outside the ten-prime set. -/
theorem core45_near_seven_large_least_remaining_small {n b c : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card = 7 → U ⊆ S → U.card = 10 →
      ∃ q ∈ T \ U, q ≤ 10 ^ 45 ∧ (∀ a ∈ T \ U, q ≤ a) ∧ S \ U = {q} := by
  intro P T S G hCount hG hUS hUCard
  have hTCard : T.card = 18 :=
    (core45_near_eighteen_large_and_small h hS hm4 he4 hb hCore hc hcD hCount).1
  have hSumCard : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hRest : (S \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hUS]
    omega
  obtain ⟨q, hOnly⟩ := Finset.card_eq_one.mp hRest
  have hqSU : q ∈ S \ U := hOnly.symm ▸ Finset.mem_singleton_self q
  obtain ⟨hqS, hqU⟩ := Finset.mem_sdiff.mp hqSU
  obtain ⟨hqT, hqHi⟩ := Finset.mem_filter.mp hqS
  refine ⟨q, Finset.mem_sdiff.mpr ⟨hqT, hqU⟩, hqHi, ?_, hOnly⟩
  intro a ha
  obtain ⟨haT, haU⟩ := Finset.mem_sdiff.mp ha
  by_cases haHi : a ≤ 10 ^ 45
  · have haSU : a ∈ S \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨haT, haHi⟩, haU⟩
    rw [hOnly] at haSU
    rw [Finset.mem_singleton.mp haSU]
  · omega

#print axioms core45_near_actual_ninth_of_tail_cap
#print axioms core45_near_eight_large_actual_ninth
#print axioms core45_near_eighteen_ten_small_catalog
#print axioms core45_near_seven_large_least_remaining_small

end OMA.Erdos1052Z11NearEightLargeActualNinth
