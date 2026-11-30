import Erdos1052Z11NearFourteenEighthCut
import Erdos1052Z11NearExactTwelveCertifiedClosure
import Erdos1052Z11NearExactTwelveEighthBroadCatalog
import Erdos1052Z11NearFourteenTailCap
import Erdos1052Z11NearEffectiveTailCap
import Erdos1052Z11Core45ElevenExponentCases
import Erdos1052Z11NearExactTenBaseCount
import Erdos1052Z11NearExtendedGroupedCountCuts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourteenNinthCut

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourteenEighthCut (near_fourteen_eighth_cut_of_tail_cap)
open OMA.Erdos1052Z11NearEffectiveTailCap (NearEffectiveTailCap)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11NearExactTenBaseCount (near_count_sub_after_close)
open OMA.Erdos1052Z11NearFourteenTailCap (near_fourteen_tail_cap_through_10_pow_38)
open OMA.Erdos1052Z11NearExtendedGroupedCountCuts (minimum_lt_grouped_count_cutoff_through_10_pow_37)
open OMA.Erdos1052Z11NearExactTwelveCertifiedClosure (eighth_critical_windows)
open OMA.Erdos1052Z11NearExactTenEarlyThresholds (near_exact_ten_early_thresholds_sharp)
open OMA.Erdos1052Z11NearFourthThresholds (near_fourth_threshold_bounds)
open OMA.Erdos1052Z11NearFifthThresholds (near_fifth_threshold_bounds)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearFourBounds
  (nearProducts near_products_eq near_weight_eq threshold_lt_of_balance)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases (nearExactTwelveSeventhCandidates)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (beforeEighthTable before_eighth_of_catalogs)
open OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog (w_tree_mem)
open private W from Erdos1052Z11Without240283
open private first_floor lt_next mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts
open private threshold_after_eight_of_window from Erdos1052Z11NearExactTwelveNinthCut

set_option maxRecDepth 25000
set_option maxHeartbeats 7500000

/-- Catalog and cutoff data for the actual ordered prefix of eight. -/
structure NearFourteenEightCatalogs (b c p q r s t u v w : ℕ) : Prop where
  first : p ∈ nearMinimumCandidates b c
  second : q ∈ nearSecondCandidates b c p
  third : r ∈ nearThirdCandidates b c p q
  fourth : s ∈ nearFourthCandidates b c p q r
  fifth : t ∈ nearFifthCandidates b c p q r s
  sixth : u ∈ nearExactTwelveSixthCandidates b c p q r s t
  seventh : v ∈ nearExactTwelveSeventhCandidates b c p q r s t u
  eighth : w ∈ (OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog.WTree b c).toList
  firstCut : p < remainingCountCutoff 11 (nearPrefixProducts b c [])
  secondCut : q < remainingCountCutoff 10 (nearPrefixProducts b c [p])
  thirdCut : r < remainingCountCutoff 9 (nearPrefixProducts b c [p,q])
  fourthCut : s < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r])
  fifthCut : t < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s])
  sixthThreshold : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28
  seventhThreshold : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) ≤ 5 * 10 ^ 30
  eighthLower : max v (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v])) < w
  eighthCut : w < remainingCountCutoff 4 (nearPrefixProducts b c [p,q,r,s,t,u,v])

/-- The certified eighth window and the effective tail budget bound the ninth exterior. -/
theorem near_fourteen_ninth_cut_with_catalogs_of_tail_cap {n b c k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ k)
    (hDP : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      insert c (coreWith2179742219647188991 b) ⊆ P)
    (hTail : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      NearEffectiveTailCap P (insert c (coreWith2179742219647188991 b))) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let C := insert c (coreWith2179742219647188991 b)
    ∃ p q r s t u v w z : ℕ,
      let xs := ([p,q,r,s,t,u,v,w] : List ℕ)
      let D := C ∪ xs.toFinset
      (∀ x ∈ [p,q,r,s,t,u,v,w,z], x ∈ P \ C) ∧
      ([p,q,r,s,t,u,v,w,z] : List ℕ).Pairwise (· < ·) ∧
      z ∈ P \ D ∧ (∀ x ∈ P \ D, z ≤ x) ∧
      lowerThreshold (nearPrefixProducts b c xs) ≤ 10 ^ 37 ∧
      p < 1167 * 10 ^ 18 ∧ q < 2221 * 10 ^ 19 ∧ r < 1063 * 10 ^ 20 ∧
      s < 1001 * 10 ^ 22 ∧ t < 1891 * 10 ^ 23 ∧ u < 481 * 10 ^ 26 ∧
      v < 851 * 10 ^ 27 ∧ w < 201 * 10 ^ 29 ∧ z < 3 * 10 ^ 37 + 7 ∧
      NearFourteenEightCatalogs b c p q r s t u v w := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let C := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hCP : C ⊆ P := hDP
  have hcP : c ∈ P := hCP (Finset.mem_insert_self c (coreWith2179742219647188991 b))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, hpList, hqList, hrList,
    hsList, htList, huList, hvList, hpq, hqr, hrs, hst, htu, huv, hvw, hpCut, hqCut, hrCut, hsCut,
    htCut, _, huHi, hT6, _, _, hvHi, hT7, hwThreshold, hwCut, hwHi, hwShape, _, _,
    _, _, _, _, _, _, hwMin⟩ :=
    near_fourteen_eighth_cut_of_tail_cap h hS hm4 he4 hb hCore hc hcD hCount hDP hTail
  let Dp := insert p C
  let Dq := insert q Dp
  let Dr := insert r Dq
  let Ds := insert s Dr
  let Dt := insert t Ds
  let Du := insert u Dt
  let Dv := insert v Du
  let Dw := insert w Dv
  let xs : List ℕ := [p,q,r,s,t,u,v,w]
  let D := C ∪ xs.toFinset
  have hCDp : C ⊆ Dp := Finset.subset_insert p C
  have hCDq : C ⊆ Dq := hCDp.trans (Finset.subset_insert q Dp)
  have hCDr : C ⊆ Dr := hCDq.trans (Finset.subset_insert r Dq)
  have hCDs : C ⊆ Ds := hCDr.trans (Finset.subset_insert s Dr)
  have hCDt : C ⊆ Dt := hCDs.trans (Finset.subset_insert t Ds)
  have hCDu : C ⊆ Du := hCDt.trans (Finset.subset_insert u Dt)
  have hCDv : C ⊆ Dv := hCDu.trans (Finset.subset_insert v Du)
  have hCD : C ⊆ D := Finset.subset_union_left
  have hOuter (x : ℕ) (hx : x ∈ xs) : x ∈ P \ C := by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp
    · exact mem_base_tail hCDp hq
    · exact mem_base_tail hCDq hr
    · exact mem_base_tail hCDr hs
    · exact mem_base_tail hCDs ht
    · exact mem_base_tail hCDt hu
    · exact mem_base_tail hCDu hv
    · exact mem_base_tail hCDv hw
  have hUnion : D = Dw := by
    ext x
    simp [D, xs, Dw, Dv, Du, Dt, Ds, Dr, Dq, Dp, or_left_comm]
  have hPrefixP : D ⊆ P := Finset.union_subset hCP
    (fun x hx => (Finset.mem_sdiff.mp (hOuter x (List.mem_toFinset.mp hx))).1)
  have hOrder : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  have hDistinct : xs.Nodup := hOrder.imp ne_of_lt
  have hDisjoint : Disjoint C xs.toFinset := Finset.disjoint_left.mpr fun x hxC hx =>
    (Finset.mem_sdiff.mp (hOuter x (List.mem_toFinset.mp hx))).2 hxC
  have hDCard : D.card = C.card + 8 := by
    change (C ∪ xs.toFinset).card = _
    rw [Finset.card_union_of_disjoint hDisjoint, List.toFinset_card_of_nodup hDistinct]
    rfl
  have hDSmall : ∀ x ∈ D \ C, x < 10 ^ 39 := by
    intro x hx
    obtain ⟨hxD, hxC⟩ := Finset.mem_sdiff.mp hx
    have hMem := List.mem_toFinset.mp ((Finset.mem_union.mp hxD).resolve_left hxC)
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hDen0 : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hCP hx)).1.pos
  have hpThreshold := threshold_lt_of_balance hCP hp (hP p (Finset.mem_sdiff.mp hp).1).1.pos hDen0
    (near_weight_eq hb hc hP hCP) (abundance_eq_of_balance hP E)
  have hpFloor := (first_floor hb hc).trans_lt hpThreshold
  have hwFloor := hpFloor.trans (hpq.trans (hqr.trans (hrs.trans (hst.trans (htu.trans (huv.trans hvw))))))
  have hwPrime := (hP w (Finset.mem_sdiff.mp hw).1).1
  have hT8 : lowerThreshold (nearPrefixProducts b c xs) ≤ 10 ^ 37 :=
    threshold_after_eight_of_window hb hc hpList hqList hrList hsList htList huList hvList hT7 hOrder
      (fun hpK hqK hrK hsK htK huK hvK =>
        eighth_critical_windows hb hc hpList hqList hrList hsList htList huList hvList
          ⟨hpCut,hqCut,hrCut,hsCut,htCut⟩ hT6 hT7 (max_lt_iff.mpr ⟨hvw,hwThreshold⟩)
          hwFloor hwHi hwCut hwPrime hwShape ⟨hpK,hqK,hrK,hsK,htK,huK,hvK⟩)
  have hNE : (P \ D).Nonempty := by
    have hOriginalCount : 14 ≤ (P \ coreWith2179742219647188991 b).card :=
      (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).1
    have hCloseCount : (P \ C).card + 1 = (P \ coreWith2179742219647188991 b).card :=
      near_count_sub_after_close hb hc hcP
    have hCloseSplit := Finset.card_sdiff_add_card_eq_card hCP
    have hPrefixSplit := Finset.card_sdiff_add_card_eq_card hPrefixP
    exact Finset.card_pos.mp (by omega)
  obtain ⟨z, hz, hzMin⟩ : ∃ z ∈ P \ D, ∀ x ∈ P \ D, z ≤ x :=
    ⟨(P \ D).min' hNE, (P \ D).min'_mem hNE, fun x hx => (P \ D).min'_le x hx⟩
  obtain ⟨hDen, hWeight⟩ := near_prefix_products_data hP hb hc hCP hDistinct hOuter
  have hm := (near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  let L := remainingCountCutoff 3 (nearPrefixProducts b c xs)
  have hL : 0 < L := by unfold L remainingCountCutoff; omega
  have hRange : L ≤ 3 * 10 ^ 37 + 7 := by
    change remainingCountCutoff 3 (nearPrefixProducts b c xs) ≤ _
    exact remaining_count_cutoff_mono hT8
  have hBigRange : L ≤ 10 ^ 38 := hRange.trans (by decide)
  have hzCut : z < L :=
    minimum_lt_grouped_count_cutoff_through_10_pow_37 (k := 3) hP E hm he hPrefixP
      (by decide) (by decide) hz hzMin hDen hWeight hT8
      (hTail D 8 L hCD hPrefixP hDCard hDSmall hL hBigRange)
  have hzHi := hzCut.trans_le hRange
  have hzDw : z ∈ P \ Dw := by rwa [← hUnion]
  have hwz : w < z := lt_next hwMin hzDw
  have hZOuter : z ∈ P \ C := mem_base_tail hCD hz
  have hOuter9 (x : ℕ) (hx : x ∈ [p,q,r,s,t,u,v,w,z]) : x ∈ P \ C := by
    change x ∈ xs ++ [z] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hOuter x hx
    · rcases List.mem_singleton.mp hx with rfl
      exact hZOuter
  have hOrder9 : ([p,q,r,s,t,u,v,w,z] : List ℕ).Pairwise (· < ·) := by
    simp
    omega
  obtain ⟨hT0, hT1, hT2⟩ := near_exact_ten_early_thresholds_sharp hb hc hpList hqList
  have hT3 := (near_fourth_threshold_bounds hb hc hpList hqList hrList).2.2.2
  have hT4 := (near_fifth_threshold_bounds hb hc hpList hqList hrList hsList).2.2.2
  have hpHi := (hpCut.trans_le (remaining_count_cutoff_mono (k := 11) hT0)).trans
    (by decide : 11 * (106055467963126275281 + 2) + 1 < 1167 * 10 ^ 18)
  have hqHi := (hqCut.trans_le (remaining_count_cutoff_mono (k := 10) hT1)).trans
    (by decide : 10 * (222 * 10 ^ 19 + 2) + 1 < 2221 * 10 ^ 19)
  have hrHi := (hrCut.trans_le (remaining_count_cutoff_mono (k := 9) hT2)).trans
    (by decide : 9 * (118 * 10 ^ 20 + 2) + 1 < 1063 * 10 ^ 20)
  have hsHi := (hsCut.trans_le (remaining_count_cutoff_mono (k := 8) hT3)).trans
    (by decide : 8 * (125 * 10 ^ 22 + 2) + 1 < 1001 * 10 ^ 22)
  have htHi := (htCut.trans_le (remaining_count_cutoff_mono (k := 7) hT4)).trans
    (by decide : 7 * (27 * 10 ^ 24 + 2) + 1 < 1891 * 10 ^ 23)
  have hBefore : ([p,q,r,s,t,u,v] : List ℕ).toFinset ⊆ beforeEighthTable b c := by
    have hEq : ([p,q,r,s,t,u,v] : List ℕ).toFinset = ({p,q,r,s,t,u,v} : Finset ℕ) := by
      ext d
      simp
    rw [hEq]
    exact before_eighth_of_catalogs hb hc hpList hqList hrList hsList htList huList hvList
  have hwCatalog := w_tree_mem hb hc hwPrime hwFloor hwHi hBefore hwShape
  have hCatalog : NearFourteenEightCatalogs b c p q r s t u v w :=
    ⟨hpList,hqList,hrList,hsList,htList,huList,hvList,hwCatalog,hpCut,hqCut,hrCut,hsCut,htCut,
      hT6,hT7,max_lt_iff.mpr ⟨hvw,hwThreshold⟩,hwCut⟩
  exact ⟨p,q,r,s,t,u,v,w,z,hOuter9,hOrder9,hz,hzMin,hT8,hpHi,hqHi,hrHi,hsHi,htHi,huHi,hvHi,hwHi,hzHi,hCatalog⟩

/-- The fourteen-exterior case supplies the effective budget from its three large primes. -/
theorem near_fourteen_ninth_cut_with_catalogs {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (he382 : 382 ≤ n.factorization 11)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 14) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let C := insert c (coreWith2179742219647188991 b)
    ∃ p q r s t u v w z : ℕ,
      let xs := ([p,q,r,s,t,u,v,w] : List ℕ)
      let D := C ∪ xs.toFinset
      (∀ x ∈ [p,q,r,s,t,u,v,w,z], x ∈ P \ C) ∧
      ([p,q,r,s,t,u,v,w,z] : List ℕ).Pairwise (· < ·) ∧
      z ∈ P \ D ∧ (∀ x ∈ P \ D, z ≤ x) ∧
      lowerThreshold (nearPrefixProducts b c xs) ≤ 10 ^ 37 ∧
      p < 1167 * 10 ^ 18 ∧ q < 2221 * 10 ^ 19 ∧ r < 1063 * 10 ^ 20 ∧
      s < 1001 * 10 ^ 22 ∧ t < 1891 * 10 ^ 23 ∧ u < 481 * 10 ^ 26 ∧
      v < 851 * 10 ^ 27 ∧ w < 201 * 10 ^ 29 ∧ z < 3 * 10 ^ 37 + 7 ∧
      NearFourteenEightCatalogs b c p q r s t u v w := by
  obtain ⟨hDP, _, _, _, _, hTail⟩ :=
    near_fourteen_tail_cap_through_10_pow_38 h hS hm4 he4 hb hCore hc hcD he382 hCount
  exact near_fourteen_ninth_cut_with_catalogs_of_tail_cap h hS hm4 he4 hb hCore hc hcD
    hCount hDP hTail

/-- The count and magnitude bounds for the first nine exterior primes. -/
theorem near_fourteen_ninth_cut {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (he382 : 382 ≤ n.factorization 11)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 14) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let C := insert c (coreWith2179742219647188991 b)
    ∃ p q r s t u v w z : ℕ,
      let xs := ([p,q,r,s,t,u,v,w] : List ℕ)
      let D := C ∪ xs.toFinset
      (∀ x ∈ [p,q,r,s,t,u,v,w,z], x ∈ P \ C) ∧
      ([p,q,r,s,t,u,v,w,z] : List ℕ).Pairwise (· < ·) ∧
      z ∈ P \ D ∧ (∀ x ∈ P \ D, z ≤ x) ∧
      lowerThreshold (nearPrefixProducts b c xs) ≤ 10 ^ 37 ∧
      p < 1167 * 10 ^ 18 ∧ q < 2221 * 10 ^ 19 ∧ r < 1063 * 10 ^ 20 ∧
      s < 1001 * 10 ^ 22 ∧ t < 1891 * 10 ^ 23 ∧ u < 481 * 10 ^ 26 ∧
      v < 851 * 10 ^ 27 ∧ w < 201 * 10 ^ 29 ∧ z < 3 * 10 ^ 37 + 7 := by
  obtain ⟨p,q,r,s,t,u,v,w,z,hOuter,hOrder,hz,hzMin,hT8,hp,hq,hr,hs,ht,hu,hv,hw,hzHi,_⟩ :=
    near_fourteen_ninth_cut_with_catalogs h hS hm4 he4 hb hCore hc hcD he382 hCount
  exact ⟨p,q,r,s,t,u,v,w,z,hOuter,hOrder,hz,hzMin,hT8,hp,hq,hr,hs,ht,hu,hv,hw,hzHi⟩

end OMA.Erdos1052Z11NearFourteenNinthCut
