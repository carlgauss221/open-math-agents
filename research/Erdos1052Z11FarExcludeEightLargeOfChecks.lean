import Erdos1052Z11ExcludeAtMostSixLarge
import Erdos1052Z11FarTenSmallOfSevenLarge
import Erdos1052Z11FarEightTailCap
import Erdos1052Z11FarTenthWeightWindow
import Erdos1052Z11FarTenthSuccessorShape
import Erdos1052Z11FarTenthShapeCatalog
import Erdos1052Z11FarEightPrefixSieve
import Erdos1052Z11FarEightPrefixWindowAt
import Erdos1052Z11RefinedFarNineCatalog
import Erdos1052Z11FarFourteenCompositeTenthBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarExcludeEightLargeOfChecks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeAtMostSixLarge (core45_at_least_seven_large_at_eighteen)
open OMA.Erdos1052Z11FarTenSmallOfSevenLarge (core45_far_ten_small_of_seven_large)
open OMA.Erdos1052Z11FarEightTailCap (grouped_exterior_tail_cap)
open OMA.Erdos1052Z11FarTenthWeightWindow (core45_far_tenth_weight_window_at_cut)
open OMA.Erdos1052Z11FarTenthSuccessorShape (core45_far_tenth_successor_shape far_nine_prime_list_floor)
open OMA.Erdos1052Z11FarTenthShapeCatalog (far_tenth_shape_mem far_tenth_shape_window_empty_sound)
open OMA.Erdos1052Z11FarTenthRoundedWindowAt (far_tenth_mem_rounded_window_at far_tenth_tail_ratio_at_eq)
open OMA.Erdos1052Z11RefinedFarNineCatalog (refined_far_nine_mem_far_nine_prime_list)
open OMA.Erdos1052Z11RefinedFarNineWithTailCap (refined_far_nine_of_short_tail_cap)
open OMA.Erdos1052Z11TwelveNinthCandidateCases (twelve_ninth_candidate_of_support)
open OMA.Erdos1052Z11TwelveNinthSupplyingCases (ninth_earlier_of_prefix)
open OMA.Erdos1052Z11SeventhEligibilityFromMinimum (seventh_earlier_subset seventh_eligibility_from_minimum)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts prefixProducts tenPrefixFeasible)
open OMA.Erdos1052Z11TenPrefixArithmetic (ten_prefix_feasible_of_ratios)
open OMA.Erdos1052Z11FarEightPrefixSieve (far_twelve_prefix_leaf_checked_with_cut)
open OMA.Erdos1052Z11FarEightPrefixWindowCheck (skipFarEightWindow)
open OMA.Erdos1052Z11FarEightPrefixWindowAt
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private core_weight_eq from Erdos1052Z11FourthPrefixGapSieve
open private ratio_weight from Erdos1052Z11EightExteriorSixGapSieve
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_prod_lt_two from Erdos1052Z11FifthExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private abundance_upper_of_tail_bound from Erdos1052Z11FarFourteenCompositeTenthBound

set_option maxRecDepth 25000
set_option maxHeartbeats 10000000

/-- The checked tenth-prime rows contradict compatible short tail bounds and a tenth-prime window. -/
theorem core45_far_contradiction_of_checked_tenth_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hHeads : ∀ i : Fin (twelvePrefixHeads b).length, farEightTightWindowHeadAtB (10 ^ 34) b i.val = true) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ C
    (∀ (D : Finset ℕ) (j L : ℕ), j ≤ 9 → D ⊆ P → D.card = C.card + j →
      (∀ p ∈ D \ C, p < 10 ^ 39) → 0 < L → L ≤ 10 ^ 30 →
      (∀ p ∈ P \ D, L ≤ p) → (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j)) →
    (∀ (D : Finset ℕ) (j L : ℕ), j ≤ 9 → D ⊆ P → D.card = C.card + j →
      (∀ p ∈ D \ C, p ≤ 10 ^ 30) → 0 < L → L ≤ 10 ^ 30 →
      (∀ p ∈ P \ D, L ≤ p) → (∏ p ∈ P \ D, W p) ≤ W L ^ (11 - j)) →
    (∀ U ⊆ T, U.card = 9 → (∀ p ∈ U, p ≤ 10 ^ 34) →
      let D := C ∪ U
      ∃ x ∈ P \ D, (∀ p ∈ P \ D, x ≤ p) ∧ x < 52 * 10 ^ 28 ∧
        (∏ p ∈ D, W p) * W x < 2 ∧
        2 ≤ (W (10 ^ 60) * W (10 ^ 34) ^ 8) * (∏ p ∈ D, W p) * W x) →
    False := by
  intro C P T hTail hFeasible hWindow
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCoreP
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy,
    hPair, hrList, hsList, htList, huList, hvList, hwList, hsFloor, _, huFloor,
    hpq, hqr, hrs, hst, htu, huv, hvw, hwy, htHi, huHi, hvHi, _, hyHi,
    hFirst, hSecond, hThird, hFourth, hFifth, hSixth, hSeventh, hEighth, hNinth,
    hwEligible, hyShape, _, hyCoreSupport⟩ :=
      refined_far_nine_of_short_tail_cap h hS hm4 he4 hb hCore hAbsent hTail
  let D1 := insert p C
  let D2 := insert q D1
  let D3 := insert r D2
  let D4 := insert s D3
  let D5 := insert t D4
  let D6 := insert u D5
  let D7 := insert v D6
  let D8 := insert w D7
  let D9 := insert y D8
  let R0 := prefixProducts b []
  let R1 := prefixProducts b [p]
  let R2 := prefixProducts b [p,q]
  let R3 := prefixProducts b [p,q,r]
  let R4 := prefixProducts b [p,q,r,s]
  let R5 := prefixProducts b [p,q,r,s,t]
  let R6 := prefixProducts b [p,q,r,s,t,u]
  let R7 := prefixProducts b [p,q,r,s,t,u,v]
  let R8 := prefixProducts b [p,q,r,s,t,u,v,w]
  let R9 := prefixProducts b [p,q,r,s,t,u,v,w,y]
  let PrefixData (D : Finset ℕ) (R : ℕ × ℕ) (j : ℕ) : Prop :=
    D ⊆ P ∧ D.card = C.card + j ∧ (∏ z ∈ D, W z) = (R.1 : ℚ) / R.2 ∧
      ∀ z ∈ D \ C, z ≤ y
  have add_prefix {D : Finset ℕ} {R : ℕ × ℕ} {j x : ℕ}
      (hPrev : PrefixData D R j) (hx : x ∈ P \ D) (hxy : x ≤ y) :
      PrefixData (insert x D) (extendProducts R x) (j + 1) := by
    obtain ⟨hDP, hDSize, hRatio, hSmall⟩ := hPrev
    obtain ⟨hxP, hxD⟩ := Finset.mem_sdiff.mp hx
    refine ⟨Finset.insert_subset hxP hDP, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hxD, hDSize, Nat.add_assoc]
    · rw [Finset.prod_insert hxD, mul_comm (W x), hRatio]
      exact ratio_weight (hP x hxP).1.pos
    · intro z hz
      obtain ⟨hzInside, hzC⟩ := Finset.mem_sdiff.mp hz
      rcases Finset.mem_insert.mp hzInside with rfl | hzD
      · exact hxy
      · exact hSmall z (Finset.mem_sdiff.mpr ⟨hzD, hzC⟩)
  have hVy := hvw.trans hwy
  have hUy := huv.trans hVy
  have hTy := htu.trans hUy
  have hSy := hst.trans hTy
  have hRy := hrs.trans hSy
  have hQy := hqr.trans hRy
  have hPy := hpq.trans hQy
  have hPre0 : PrefixData C R0 0 := by
    refine ⟨hCoreP, by simp, (core_weight_eq hb).symm, ?_⟩
    simp
  have hPre1 : PrefixData D1 R1 1 := add_prefix hPre0 hp hPy.le
  have hPre2 : PrefixData D2 R2 2 := add_prefix hPre1 hq hQy.le
  have hPre3 : PrefixData D3 R3 3 := add_prefix hPre2 hr hRy.le
  have hPre4 : PrefixData D4 R4 4 := add_prefix hPre3 hs hSy.le
  have hPre5 : PrefixData D5 R5 5 := add_prefix hPre4 ht hTy.le
  have hPre6 : PrefixData D6 R6 6 := add_prefix hPre5 hu hUy.le
  have hPre7 : PrefixData D7 R7 7 := add_prefix hPre6 hv hVy.le
  have hPre8 : PrefixData D8 R8 8 := add_prefix hPre7 hw hwy.le
  have hPre9 : PrefixData D9 R9 9 := add_prefix hPre8 hy le_rfl
  have denominator_pos {D : Finset ℕ} {R : ℕ × ℕ} {j : ℕ}
      (hPre : PrefixData D R j) : 0 < R.2 := by
    by_contra! h
    have hZero : R.2 = 0 := by omega
    have hPos : 0 < ∏ z ∈ D, W z :=
      Finset.prod_pos fun z _ => zero_lt_one.trans_le (weight_one z)
    rw [hPre.2.2.1, hZero, Nat.cast_zero, div_zero] at hPos
    exact (lt_irrefl _ hPos)
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCoreP
  have abundance := abundance_eq_of_balance hP E
  have feasible {D : Finset ℕ} {R : ℕ × ℕ} {x j : ℕ}
      (hPre : PrefixData D R j) (hj : j ≤ 9) (hx : x ∈ P) (hxy : x ≤ y)
      (hFloor : ∀ z ∈ P \ D, x ≤ z) : tenPrefixFeasible R x (11 - j) := by
    have hPos := (hP x hx).1.pos
    have hyBound : y ≤ 10 ^ 30 := hyHi.le.trans (by decide)
    have hRaw := core_prod_lt_two hP E hPre.1
    have hBound := hFeasible D j x hj hPre.1 hPre.2.1
      (fun p hp => (hPre.2.2.2 p hp).trans hyBound) hPos (hxy.trans hyBound) hFloor
    have hUpper := abundance_upper_of_tail_bound hm he hPre.1 abundance hBound
    rw [hPre.2.2.1] at hRaw hUpper
    exact ten_prefix_feasible_of_ratios (denominator_pos hPre) hPos hRaw hUpper
  have later {D : Finset ℕ} {x : ℕ} (hMin : ∀ z ∈ P \ D, x ≤ z) :
      ∀ z ∈ P \ insert x D, x ≤ z := by
    intro z hz
    obtain ⟨hzP, hzOut⟩ := Finset.mem_sdiff.mp hz
    exact hMin z (Finset.mem_sdiff.mpr ⟨hzP, fun hD => hzOut (Finset.mem_insert_of_mem hD)⟩)
  have hF1 : tenPrefixFeasible R1 p 10 :=
    feasible hPre1 (by decide) (Finset.mem_sdiff.mp hp).1 hPy.le (later hFirst)
  have hF2 : tenPrefixFeasible R2 q 9 :=
    feasible hPre2 (by decide) (Finset.mem_sdiff.mp hq).1 hQy.le (later hSecond)
  have hF3 : tenPrefixFeasible R3 r 8 :=
    feasible hPre3 (by decide) (Finset.mem_sdiff.mp hr).1 hRy.le (later hThird)
  have hF4 : tenPrefixFeasible R4 s 7 :=
    feasible hPre4 (by decide) (Finset.mem_sdiff.mp hs).1 hSy.le (later hFourth)
  have hF5 : tenPrefixFeasible R5 t 6 :=
    feasible hPre5 (by decide) (Finset.mem_sdiff.mp ht).1 hTy.le (later hFifth)
  have hF6 : tenPrefixFeasible R6 u 5 :=
    feasible hPre6 (by decide) (Finset.mem_sdiff.mp hu).1 hUy.le (later hSixth)
  have hF7 : tenPrefixFeasible R7 v 4 :=
    feasible hPre7 (by decide) (Finset.mem_sdiff.mp hv).1 hVy.le (later hSeventh)
  have hF8 : tenPrefixFeasible R8 w 3 :=
    feasible hPre8 (by decide) (Finset.mem_sdiff.mp hw).1 hwy.le (later hEighth)
  have hF9 : tenPrefixFeasible R9 y 2 :=
    feasible hPre9 (by decide) (Finset.mem_sdiff.mp hy).1 le_rfl (later hNinth)
  have hCSub : C ⊆ D8 :=
    (Finset.subset_insert p C).trans ((Finset.subset_insert q D1).trans
      ((Finset.subset_insert r D2).trans ((Finset.subset_insert s D3).trans
        ((Finset.subset_insert t D4).trans ((Finset.subset_insert u D5).trans
          ((Finset.subset_insert v D6).trans (Finset.subset_insert w D7)))))))
  obtain ⟨hyP, hyOut⟩ := Finset.mem_sdiff.mp hy
  have hyOutC : y ∉ C := fun hyC => hyOut (hCSub hyC)
  have hCatalog := ninth_earlier_of_prefix hb hPair hrList hsList htList huList hvList hwList hrs
  obtain ⟨hyList, hyEligible⟩ := twelve_ninth_candidate_of_support hP E hm4 he4 hb hCoreP hyP hyOutC
    hCatalog hwList hwy hyHi hyShape hyCoreSupport
  let U6 : Finset ℕ := {p,q,r,s,t,u}
  have hD6U : D6 = C ∪ U6 := by
    ext a
    simp only [D6,D5,D4,D3,D2,D1,U6,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      or_assoc, or_left_comm, or_comm]
  have hU6P : U6 ⊆ P := Finset.Subset.trans
    (Finset.subset_union_right (s₁ := C)) (hD6U ▸ hPre6.1)
  obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
  have hvEarlier := seventh_earlier_subset hb hPair hrList hsList htList huList hrs
  have hvEligible := seventh_eligibility_from_minimum hP E hm4 he4 hb hCoreP hU6P hvEarlier hvP
    (hD6U ▸ hvOut) (hD6U ▸ hSeventh) (hvHi.trans (by decide)) huFloor huv
  let U : Finset ℕ := {p,q,r,s,t,u,v,w,y}
  have hD9U : D9 = C ∪ U := by
    ext a
    simp only [D9,D8,D7,D6,D5,D4,D3,D2,D1,U,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      or_assoc, or_left_comm, or_comm]
  have hUCardHi : U.card ≤ 9 := by
    have hUList : U = ([p,q,r,s,t,u,v,w,y] : List ℕ).toFinset := by simp [U]
    rw [hUList]
    exact List.toFinset_card_le _
  have hCSub9 := hCSub.trans (Finset.subset_insert y D8)
  have hAfterCore : (D9 \ C).card = 9 := by
    rw [Finset.card_sdiff_of_subset hCSub9, hPre9.2.1]
    omega
  have hAfterSub : D9 \ C ⊆ U := by
    rw [hD9U]
    intro z hz
    obtain ⟨hzInside, hzC⟩ := Finset.mem_sdiff.mp hz
    exact (Finset.mem_union.mp hzInside).resolve_left hzC
  have hUEq : D9 \ C = U :=
    Finset.eq_of_subset_of_card_le hAfterSub (hUCardHi.trans_eq hAfterCore.symm)
  have hUCard : U.card = 9 := hUEq ▸ hAfterCore
  have hUT : U ⊆ T := by
    rw [← hUEq]
    intro z hz
    obtain ⟨hzD, hzC⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨hPre9.1 hzD, hzC⟩
  have hUSmall (z : ℕ) (hz : z ∈ U) : z ≤ 10 ^ 34 :=
    (hPre9.2.2.2 z (hUEq.symm ▸ hz)).trans (hyHi.le.trans (by decide))
  have hUP : U ⊆ P := fun z hz => (Finset.mem_sdiff.mp (hUT hz)).1
  obtain ⟨hFreeCore, hFree11, _⟩ := free_data b hb
  have hUnique := (facts hP (supported_eleven (e := n.factorization 11)) E).2.2.1
  have hDisjoint (d : ℕ) (hd : d ∈ free b) :
      ∀ x ∈ U, ∀ y ∈ U, d ∣ x + 1 → d ∣ y + 1 → x = y := by
    obtain ⟨hdPr, hd2⟩ := hP d (hCoreP (hFreeCore hd))
    have hd11 : d ≠ 11 := fun eq => hFree11 (eq ▸ hd)
    intro a ha c hc haDvd hcDvd
    exact hUnique d hdPr hd2 (by simpa using hd11) a (hUP ha) c (hUP hc) haDvd hcDvd
  obtain ⟨I, hI, hLeaf⟩ := far_twelve_prefix_leaf_checked_with_cut 1
    (farEightWindowLeafAt (10 ^ 34)) skipFarEightWindow far_eight_window_skip_at_sound hHeads hb hPair hrList hsList
    htList huList hvList hwList hyList hsFloor hqr hrs hst htu huv hvw hwy htHi huHi hvHi hyHi
    hDisjoint hvEligible hwEligible hyEligible hF1 hF2 hF3 hF4 hF5 hF6 hF7 hF8 hF9
  have hCat := refined_far_nine_mem_far_nine_prime_list hb hPair hrList hsList htList huList
    hvList hwList hyList hrs htHi huHi hvHi hyHi
  obtain ⟨x, hx, hxMin, hxCap, hRaw, hUpper⟩ := hWindow U hUT hUCard hUSmall
  have hxD9 : x ∈ P \ D9 := hD9U.symm ▸ hx
  obtain ⟨hxP, hxNotD9⟩ := Finset.mem_sdiff.mp hxD9
  have hxD8 : x ∈ P \ D8 := Finset.mem_sdiff.mpr
    ⟨hxP, fun hxIn => hxNotD9 (Finset.mem_insert_of_mem hxIn)⟩
  have hyx : y < x := lt_of_le_of_ne (hNinth x hxD8)
    (fun eq => hxNotD9 (eq ▸ Finset.mem_insert_self y D8))
  have hyU : y ∈ U := by simp [U]
  have hxLo : 58922351164924629223 ≤ x := (far_nine_prime_list_floor (hCat y hyU)).trans hyx.le
  obtain ⟨a, j, M, ha, _, hj, hShape, hMultipliers⟩ :=
    core45_far_tenth_successor_shape h hS hm4 he4 hb hCore hUT hCat hx hxMin hxCap
  have hxMem := far_tenth_shape_mem hxLo hxCap ha hj
    (hMultipliers.imp id fun ⟨d, hd, k, hk, hEq⟩ => ⟨d, hCat d hd, k, hk, hEq⟩) hShape
  rw [← hD9U, hPre9.2.2.1] at hRaw hUpper
  have hB : 0 < (10 : ℕ) ^ 34 := by decide
  rw [← far_tenth_tail_ratio_at_eq hB] at hUpper
  obtain ⟨hLower, hUpper⟩ :=
    far_tenth_mem_rounded_window_at hB hI (denominator_pos hPre9) hyx hxCap hRaw hUpper
  exact far_tenth_shape_window_empty_sound hLeaf hxMem hLower hUpper

/-- A checked catalogue excludes eight large exteriors in the far profiles. -/
theorem core45_far_seven_above_1e34_of_checked_heads {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hHeads : ∀ i : Fin (twelvePrefixHeads b).length, farEightTightWindowHeadAtB (10 ^ 34) b i.val = true) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ C
    let G := T.filter (fun p => 10 ^ 34 < p)
    T.card ≤ 18 → G.card = 7 := by
  intro C P T G hCount
  let G45 := T.filter (fun p => (10 : ℕ) ^ 45 < p)
  have hSeven : 7 ≤ G45.card :=
    core45_at_least_seven_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hG45G : G45 ⊆ G := by
    intro p hp
    obtain ⟨hpT, hpBig⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpT, (by decide : (10 : ℕ) ^ 34 ≤ 10 ^ 45).trans_lt hpBig⟩
  have hSeven34 := hSeven.trans (Finset.card_le_card hG45G)
  obtain ⟨_, U10, hU10, hU10Card, hU10Short, _⟩ :=
    core45_far_ten_small_of_seven_large h hS hm4 he4 hb hCore hAbsent hCount hSeven
  change U10 ⊆ T at hU10
  have hGSub : G ⊆ T \ U10 := by
    intro p hp
    obtain ⟨hpT, hpBig⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpT, fun hpU =>
      ((hU10Short p hpU).le.trans (by decide : 52 * 10 ^ 28 ≤ (10 : ℕ) ^ 34)).not_gt hpBig⟩
  have hGUpper : G.card ≤ 8 := by
    have hCard : (T \ U10).card + U10.card = T.card := Finset.card_sdiff_add_card_eq_card hU10
    have hSubCard := Finset.card_le_card hGSub
    omega
  by_contra hNotSeven
  have hEight : G.card = 8 := by omega
  obtain ⟨_, _, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCoreP
  obtain ⟨H, hHG, hHCard⟩ := Finset.exists_subset_card_eq hSeven
  have hTail (D : Finset ℕ) (j L : ℕ) (_hj : j ≤ 9) (hDP : D ⊆ P)
      (hDCard : D.card = C.card + j) (hShort : ∀ p ∈ D \ C, p < 10 ^ 39)
      (hL : 0 < L) (hLHi : L ≤ 10 ^ 30) (hFloor : ∀ p ∈ P \ D, L ≤ p) :
      (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j) :=
    grouped_exterior_tail_cap (k := 7) (B := 10 ^ 45) hCoreP hCount
      (hHG.trans (Finset.filter_subset _ _)) hHCard (fun _ hp => (Finset.mem_filter.mp (hHG hp)).2)
      hDP hDCard (fun p hp => (hShort p hp).le.trans (by decide)) (by decide) hL hFloor
      ((by decide +kernel : W (10 ^ 45) ^ 7 ≤ W (10 ^ 30)).trans
        (weight_antitone_of_pos hL hLHi))
  have hFeasible (D : Finset ℕ) (j L : ℕ) (_hj : j ≤ 9) (hDP : D ⊆ P)
      (hDCard : D.card = C.card + j) (hShort : ∀ p ∈ D \ C, p ≤ 10 ^ 30)
      (hL : 0 < L) (hLHi : L ≤ 10 ^ 30) (hFloor : ∀ p ∈ P \ D, L ≤ p) :
      (∏ p ∈ P \ D, W p) ≤ W L ^ (11 - j) :=
    grouped_exterior_tail_cap (H := G) (k := 8) (B := 10 ^ 34)
      hCoreP hCount (Finset.filter_subset _ _) hEight (fun _ hp => (Finset.mem_filter.mp hp).2)
      hDP hDCard (fun p hp => (hShort p hp).trans (by decide)) (by decide) hL hFloor
      ((by decide +kernel : W (10 ^ 34) ^ 8 ≤ W (10 ^ 30)).trans
        (weight_antitone_of_pos hL hLHi))
  refine core45_far_contradiction_of_checked_tenth_window h hS hm4 he4 hb hCore hAbsent hHeads
    hTail hFeasible ?_
  intro U hUT hUCard hUSmall
  obtain ⟨x, hx, hxMin, hxCap, _, hRaw, hUpper⟩ :=
    core45_far_tenth_weight_window_at_cut (B := 10 ^ 34) h hS hm4 he4 hb hCore hAbsent (by decide)
      hCount hEight U hUT hUCard hUSmall
  exact ⟨x, hx, hxMin, hxCap, hRaw, hUpper⟩

#print axioms core45_far_contradiction_of_checked_tenth_window
#print axioms core45_far_seven_above_1e34_of_checked_heads

end OMA.Erdos1052Z11FarExcludeEightLargeOfChecks
