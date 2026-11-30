import Erdos1052Z11NearSixteenEighthCut
import Erdos1052Z11NearExactTwelveCertifiedClosure
import Erdos1052Z11NearSixteenNinthThreshold
import Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes
import Erdos1052Z11NearExactTwelveEighthSuccessorShapes
import Erdos1052Z11NearSixteenTailCap
import Erdos1052Z11NearSixteenUngroupedCutoff
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenNinthCut

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenEighthCut (near_sixteen_eighth_cut)
open OMA.Erdos1052Z11NearSixteenTailCap (near_sixteen_tail_cap)
open OMA.Erdos1052Z11NearSixteenUngroupedCutoff (near_sixteen_ungrouped_minimum_lt_cutoff)
open OMA.Erdos1052Z11NearExactTwelveCertifiedClosure (eighth_critical_windows)
open OMA.Erdos1052Z11NearSixteenNinthThreshold (near_sixteen_ninth_threshold)
open OMA.Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes (near_sixteen_ninth_successor_shape)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearExactTwelveEighthSuccessorShapes (near_exact_twelve_eighth_successor_shape)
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
open private W from Erdos1052Z11Without240283
open private first_floor lt_next mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts
open private threshold_after_eight_of_window from Erdos1052Z11NearExactTwelveNinthCut

set_option maxRecDepth 25000
set_option maxHeartbeats 7500000

/-- The certified eighth window and the seven tail weights give a
bound on the ninth exterior in the close-prime sixteen-exterior profiles. -/
theorem near_sixteen_ninth_cut {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (he382 : 382 ≤ n.factorization 11)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 16) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let C := insert c (coreWith2179742219647188991 b)
    ∃ p q r s t u v w z : ℕ,
      let xs := ([p,q,r,s,t,u,v,w] : List ℕ)
      let D := C ∪ xs.toFinset
      (∀ x ∈ [p,q,r,s,t,u,v,w,z], x ∈ P \ C) ∧
      ([p,q,r,s,t,u,v,w,z] : List ℕ).Pairwise (· < ·) ∧
      z ∈ P \ D ∧ (∀ x ∈ P \ D, z ≤ x) ∧
      lowerThreshold (nearPrefixProducts b c xs) ≤ 10 ^ 37 ∧
      p < 1379 * 10 ^ 18 ∧ q < 2665 * 10 ^ 19 ∧ r < 1299 * 10 ^ 20 ∧
      s < 1251 * 10 ^ 22 ∧ t < 2431 * 10 ^ 23 ∧ u < 641 * 10 ^ 26 ∧
      v < 1191 * 10 ^ 27 ∧ w < 301 * 10 ^ 29 ∧ z < remainingCountCutoff 7 (nearPrefixProducts b c xs) ∧
      z < 7 * 10 ^ 37 + 15 ∧
      ((∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 125 ∧ j ≤ 36 ∧ F ⊆ availableFactors b c ∧
        F.card ≤ 4 ∧ z + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
        (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 60 ∧ j ≤ 17 ∧ d ∈ xs.toFinset ∧ z + 1 = 2 ^ a * 11 ^ j * d) ∨
        (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 30 ∧ j ≤ 8 ∧ d ∈ xs.toFinset ∧
          f ∈ availableFactors b c ∧ f ≤ b ∧ z + 1 = 2 ^ a * 11 ^ j * d * f)) := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let C := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hCP, H, hH, hHCard, hHBig, _⟩ :=
    near_sixteen_tail_cap h hS hm4 he4 hb hCore hc hcD he382 hCount
  have hcP : c ∈ P := hCP (Finset.mem_insert_self c (coreWith2179742219647188991 b))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, hpList, hqList, hrList,
    hsList, htList, huList, hvList, hpq, hqr, hrs, hst, htu, huv, hvw, hpCut, hqCut, hrCut, hsCut,
    htCut, _, huHi, huThreshold, hT6, hvThreshold, _, hvHi, hT7, hwThreshold, _, hwHi, _, hCountAfter, hPMin,
    _, _, _, _, _, _, hwMin⟩ := near_sixteen_eighth_cut h hS hm4 he4 hb hCore hc hcD he382 hCount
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
  have hDP : D ⊆ P := Finset.union_subset hCP
    (fun x hx => (Finset.mem_sdiff.mp (hOuter x (List.mem_toFinset.mp hx))).1)
  have hOrder : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  have hDistinct : xs.Nodup := hOrder.imp ne_of_lt
  have hDSmall : ∀ x ∈ D \ C, x < 10 ^ 32 := by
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
  let prior : List ℕ := [p,q,r,s,t,u,v]
  have hPrior : C ∪ prior.toFinset = Dv := by
    ext x
    simp [prior, Dv, Du, Dt, Ds, Dr, Dq, Dp, or_left_comm]
  have hPriorSub : prior.toFinset ⊆ P \ C := by
    intro x hx
    exact hOuter x (List.mem_append_left [w] (List.mem_toFinset.mp hx))
  have hPriorFloor (x : ℕ) (hx : x ∈ prior.toFinset) : 41000000000000000000 ≤ x :=
    hpFloor.le.trans (hPMin x (hPriorSub hx))
  have hwOuter : w ∈ P \ (C ∪ prior.toFinset) := by rw [hPrior]; exact hw
  have hwPriorMin : ∀ x ∈ P \ (C ∪ prior.toFinset), w ≤ x := by
    simpa only [hPrior] using hwMin
  have hT8 : lowerThreshold (nearPrefixProducts b c xs) ≤ 10 ^ 37 :=
    near_sixteen_ninth_threshold hb hc hpList hqList hrList hsList htList
      htu huv hvw huThreshold hvThreshold hwThreshold hT6 hT7 huList hvList
      (fun hpOld hqOld hrOld hsOld htOld _ _ hwOld huMem hvMem => by
        have hwOldHi : w < 201 * 10 ^ 29 :=
          (hwOld.trans_le (remaining_count_cutoff_mono (k := 4) hT7)).trans
            (by decide : 4 * (5 * 10 ^ 30 + 2) + 1 < 201 * 10 ^ 29)
        have hwOldShape := near_exact_twelve_eighth_successor_shape hP E hm4 he4 hb hc hCP
          hPriorSub hPriorFloor hwOuter hwPriorMin hwOldHi
        exact threshold_after_eight_of_window hb hc hpList hqList hrList hsList htList huMem hvMem hT7 hOrder
          (fun hpK hqK hrK hsK htK huK hvK =>
            eighth_critical_windows hb hc hpList hqList hrList hsList htList huMem hvMem
              ⟨hpOld,hqOld,hrOld,hsOld,htOld⟩ hT6 hT7 (max_lt_iff.mpr ⟨hvw,hwThreshold⟩)
              hwFloor hwOldHi hwOld hwPrime hwOldShape ⟨hpK,hqK,hrK,hsK,htK,huK,hvK⟩))
  have hNE : (P \ D).Nonempty := by
    have hHNE : H.Nonempty := Finset.card_pos.mp (by rw [hHCard]; decide)
    obtain ⟨x, hx⟩ := hHNE
    obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp (hH hx)
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxP, fun hxD =>
      (hDSmall x (Finset.mem_sdiff.mpr ⟨hxD, hxC⟩)).not_ge (hHBig x hx)⟩⟩
  obtain ⟨z, hz, hzMin⟩ : ∃ z ∈ P \ D, ∀ x ∈ P \ D, z ≤ x :=
    ⟨(P \ D).min' hNE, (P \ D).min'_mem hNE, fun x hx => (P \ D).min'_le x hx⟩
  obtain ⟨hDen, hWeight⟩ := near_prefix_products_data hP hb hc hCP hDistinct hOuter
  have hm := (near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  let L := remainingCountCutoff 7 (nearPrefixProducts b c xs)
  have hRange : L ≤ 7 * 10 ^ 37 + 15 := by
    change remainingCountCutoff 7 (nearPrefixProducts b c xs) ≤ _
    exact remaining_count_cutoff_mono hT8
  have hTailCount : (P \ D).card ≤ 7 := by
    rw [hUnion]
    exact hCountAfter
  have hzCut : z < L :=
    near_sixteen_ungrouped_minimum_lt_cutoff hP E hm he hDP hTailCount hz hzMin hDen hWeight hT8
  have hzHi := hzCut.trans_le hRange
  have hUSub : xs.toFinset ⊆ P \ C := fun x hx => hOuter x (List.mem_toFinset.mp hx)
  have hUFloor (x : ℕ) (hx : x ∈ xs.toFinset) : 41000000000000000000 ≤ x :=
    hpFloor.le.trans (hPMin x (hUSub hx))
  have hzShape := near_sixteen_ninth_successor_shape hP E hm4 he4 hb hc hCP hUSub hUFloor hz hzMin hzHi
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
  have hpHi := (hpCut.trans_le (remaining_count_cutoff_mono (k := 13) hT0)).trans
    (by decide : 13 * (106055467963126275281 + 2) + 1 < 1379 * 10 ^ 18)
  have hqHi := (hqCut.trans_le (remaining_count_cutoff_mono (k := 12) hT1)).trans
    (by decide : 12 * (222 * 10 ^ 19 + 2) + 1 < 2665 * 10 ^ 19)
  have hrHi := (hrCut.trans_le (remaining_count_cutoff_mono (k := 11) hT2)).trans
    (by decide : 11 * (118 * 10 ^ 20 + 2) + 1 < 1299 * 10 ^ 20)
  have hsHi := (hsCut.trans_le (remaining_count_cutoff_mono (k := 10) hT3)).trans
    (by decide : 10 * (125 * 10 ^ 22 + 2) + 1 < 1251 * 10 ^ 22)
  have htHi := (htCut.trans_le (remaining_count_cutoff_mono (k := 9) hT4)).trans
    (by decide : 9 * (27 * 10 ^ 24 + 2) + 1 < 2431 * 10 ^ 23)
  exact ⟨p,q,r,s,t,u,v,w,z,hOuter9,hOrder9,hz,hzMin,hT8,hpHi,hqHi,hrHi,hsHi,htHi,huHi,hvHi,hwHi,hzCut,hzHi,hzShape⟩

end OMA.Erdos1052Z11NearSixteenNinthCut
