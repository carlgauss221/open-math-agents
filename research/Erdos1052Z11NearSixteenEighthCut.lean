import Erdos1052Z11NearExactTwelveSeventhCandidateCases
import Erdos1052Z11NearExactTwelveSeventhSuccessorShapes
import Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes
import Erdos1052Z11NearSixteenSeventhCut
import Erdos1052Z11NearSixteenTailCap
import Erdos1052Z11NearGroupedCountCuts
import Erdos1052Z11NearSixteenEighthThreshold
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenEighthCut

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11NearFourBounds
  (nearProducts near_products_eq near_weight_eq threshold_lt_of_balance)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes (near_sixteen_eighth_successor_shape)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases
  (nearExactTwelveSeventhCandidates seventh_catalog_of_successor_shape)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearExactTwelveSeventhSuccessorShapes (near_exact_twelve_seventh_successor_shape)
open OMA.Erdos1052Z11NearSixteenEighthThreshold (near_sixteen_eighth_threshold)
open OMA.Erdos1052Z11NearSixteenSeventhCut (near_sixteen_seventh_cut)
open OMA.Erdos1052Z11NearSixteenTailCap (near_sixteen_tail_cap_through_31e30)
open OMA.Erdos1052Z11NearGroupedCountCuts (minimum_lt_grouped_count_cutoff_at_twelve)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open private W from Erdos1052Z11Without240283
open private first_floor lt_next mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private card_sdiff_insert_of_mem remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

/-- With a close prime and at most sixteen original exteriors, the first eight
minima beyond the enlarged core satisfy the certified bounds and successor restrictions. -/
theorem near_sixteen_eighth_cut {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (he382 : 382 ≤ n.factorization 11)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 16) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p D)))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p D))))),
      ∃ w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p D)))))),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧
      (u < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r,s,t]) →
        u ∈ nearExactTwelveSixthCandidates b c p q r s t) ∧
      (v < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s,t,u]) →
        v ∈ nearExactTwelveSeventhCandidates b c p q r s t u) ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧
      p < remainingCountCutoff 13 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 12 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 11 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 10 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 9 (nearPrefixProducts b c [p,q,r,s]) ∧
      u < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r,s,t]) ∧ u < 641 * 10 ^ 26 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) < u ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) < v ∧
      v < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s,t,u]) ∧ v < 1191 * 10 ^ 27 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) ≤ 5 * 10 ^ 30 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) < w ∧
      w < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r,s,t,u,v]) ∧ w < 301 * 10 ^ 29 ∧
      ((∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 104 ∧ j ≤ 29 ∧ F ⊆ availableFactors b c ∧
        F.card ≤ 3 ∧ w + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
        (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 39 ∧ j ≤ 11 ∧ d ∈ ([p,q,r,s,t,u,v] : List ℕ).toFinset ∧
          w + 1 = 2 ^ a * 11 ^ j * d) ∨
        (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 9 ∧ j ≤ 2 ∧ d ∈ ([p,q,r,s,t,u,v] : List ℕ).toFinset ∧
          f ∈ availableFactors b c ∧ f ≤ 165030587263 ∧ w + 1 = 2 ^ a * 11 ^ j * d * f)) ∧
      (P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p D)))))))).card ≤ 7 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p D), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p D)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p D))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p D)))), u ≤ x) ∧
      (∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p D))))), v ≤ x) ∧
      ∀ x ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p D)))))), w ≤ x := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let D := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hDP, G, hG, hGCard, hGBig, hTail⟩ :=
    near_sixteen_tail_cap_through_31e30 h hS hm4 he4 hb hCore hc hcD he382 hCount
  have hcP : c ∈ P := hDP (Finset.mem_insert_self c (coreWith2179742219647188991 b))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, hpList, hqList, hrList, hsList,
    htList, huList, hpq, hqr, hrs, hst, htu, huv, hpCut, hqCut, hrCut, hsCut, htCut,
    huCut, huHi, huThreshold, hT6, hvThreshold, hvCut, hvHi, _, hEight, hpMin, hqMin, hrMin, hsMin,
    htMin, huMin, hvMin⟩ := near_sixteen_seventh_cut h hS hm4 he4 hb hCore hc hcD he382 hCount
  let Dp := insert p D
  let Dq := insert q Dp
  let Dr := insert r Dq
  let Ds := insert s Dr
  let Dt := insert t Ds
  let Du := insert u Dt
  let Dv := insert v Du
  let xs : List ℕ := [p,q,r,s,t,u,v]
  have hDp : D ⊆ Dp := Finset.subset_insert p D
  have hDq : D ⊆ Dq := hDp.trans (Finset.subset_insert q Dp)
  have hDr : D ⊆ Dr := hDq.trans (Finset.subset_insert r Dq)
  have hDs : D ⊆ Ds := hDr.trans (Finset.subset_insert s Dr)
  have hDt : D ⊆ Dt := hDs.trans (Finset.subset_insert t Ds)
  have hDu : D ⊆ Du := hDt.trans (Finset.subset_insert u Dt)
  have hOuter (x : ℕ) (hx : x ∈ xs) : x ∈ P \ D := by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp
    · exact mem_base_tail hDp hq
    · exact mem_base_tail hDq hr
    · exact mem_base_tail hDr hs
    · exact mem_base_tail hDs ht
    · exact mem_base_tail hDt hu
    · exact mem_base_tail hDu hv
  have hDistinct : xs.Nodup := by
    simp [xs]
    omega
  have hUnion : D ∪ xs.toFinset = Dv := by
    ext x
    simp [xs, Dv, Du, Dt, Ds, Dr, Dq, Dp, or_left_comm]
  have hDvP : Dv ⊆ P := hUnion ▸ Finset.union_subset hDP
    (fun x hx => (Finset.mem_sdiff.mp (hOuter x (List.mem_toFinset.mp hx))).1)
  obtain ⟨hDen, hW0⟩ := near_prefix_products_data hP hb hc hDP hDistinct hOuter
  have hW : (∏ x ∈ Dv, W x) = ((nearPrefixProducts b c xs).1 : ℚ) / (nearPrefixProducts b c xs).2 :=
    hUnion ▸ hW0
  have hAbundance := abundance_eq_of_balance hP E
  have hpPos := (hP p (Finset.mem_sdiff.mp hp).1).1.pos
  have hInitialDen : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hpThreshold := threshold_lt_of_balance hDP hp hpPos hInitialDen
    (near_weight_eq hb hc hP hDP) hAbundance
  have hFloor := (first_floor hb hc).trans_lt hpThreshold
  have hvFloor := hFloor.trans (hpq.trans (hqr.trans (hrs.trans (hst.trans (htu.trans huv)))))
  let prior : List ℕ := [p,q,r,s,t,u]
  have hPrior : D ∪ prior.toFinset = Du := by
    ext x
    simp [prior, Du, Dt, Ds, Dr, Dq, Dp, or_left_comm]
  have hvOuter : v ∈ P \ (D ∪ prior.toFinset) := by rw [hPrior]; exact hv
  have hPriorP : prior.toFinset ⊆ P := by
    intro x hx
    have hxList := List.mem_toFinset.mp hx
    have hxAll : x ∈ xs := List.mem_append_left [v] hxList
    exact (Finset.mem_sdiff.mp (hOuter x hxAll)).1
  have hPriorSub : prior.toFinset ⊆ P \ D := by
    intro x hx
    exact hOuter x (List.mem_append_left [v] (List.mem_toFinset.mp hx))
  have hPriorFloor (d : ℕ) (hd : d ∈ prior.toFinset) : 41000000000000000000 ≤ d :=
    hFloor.le.trans (hpMin d (hPriorSub hd))
  have hvPriorMin : ∀ d ∈ P \ (D ∪ prior.toFinset), v ≤ d := by
    simpa only [hPrior] using hvMin
  let R := nearPrefixProducts b c [p,q,r,s,t,u]
  have hvList (hvOldCut : v < remainingCountCutoff 5 R) :
      v ∈ nearExactTwelveSeventhCandidates b c p q r s t u := by
    have hvOldHi : v < 851 * 10 ^ 27 :=
      (hvOldCut.trans_le (remaining_count_cutoff_mono (k := 5) hT6)).trans
        (by decide : 5 * (17 * 10 ^ 28 + 2) + 1 < 851 * 10 ^ 27)
    have hvOldShape := near_exact_twelve_seventh_successor_shape hP E hm4 he4 hb hc hDP
      hPriorSub hPriorFloor hvOuter hvPriorMin hvOldHi
    exact seventh_catalog_of_successor_shape hP E (by simp) hb hc hDP
      hPriorP hvOuter hvFloor huv hvThreshold hvOldCut hvOldHi hvOldShape
  have hT := near_sixteen_eighth_threshold hb hc hpList hqList hrList hsList htList
    htu huv huThreshold hvThreshold hT6 huList hvList
  have hDvContains : D ⊆ Dv := hDu.trans (Finset.subset_insert v Du)
  have hDvCard : Dv.card = D.card + 7 := by
    change (insert v (insert u (insert t (insert s (insert r (insert q (insert p D))))))).card = _
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp ht).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hs).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hr).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hq).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hp).2]
  have hDvSmall : ∀ a ∈ Dv \ D, a < 10 ^ 32 := by
    intro a ha
    obtain ⟨haDv, haD⟩ := Finset.mem_sdiff.mp ha
    rw [← hUnion] at haDv
    have hMem := List.mem_toFinset.mp ((Finset.mem_union.mp haDv).resolve_left haD)
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hNE : (P \ Dv).Nonempty := by
    have hGNE : G.Nonempty := Finset.card_pos.mp (by rw [hGCard]; decide)
    obtain ⟨a, ha⟩ := hGNE
    obtain ⟨haP, haOut⟩ := Finset.mem_sdiff.mp (hG ha)
    exact ⟨a, Finset.mem_sdiff.mpr ⟨haP, fun haDv =>
      (hDvSmall a (Finset.mem_sdiff.mpr ⟨haDv, haOut⟩)).not_ge (hGBig a ha)⟩⟩
  obtain ⟨w, hw, hwMin⟩ : ∃ w ∈ P \ Dv, ∀ x ∈ P \ Dv, w ≤ x :=
    ⟨(P \ Dv).min' hNE, (P \ Dv).min'_mem hNE, fun x hx => (P \ Dv).min'_le x hx⟩
  have hm := (near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  have hAbsolute : remainingCountCutoff 6 (nearPrefixProducts b c xs) < 301 * 10 ^ 29 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.add_le_add_right hT 2)) 1).trans_lt
      (by decide : 6 * (5 * 10 ^ 30 + 2) + 1 < 301 * 10 ^ 29)
  have hLPos : 0 < remainingCountCutoff 6 (nearPrefixProducts b c xs) := by
    unfold remainingCountCutoff
    omega
  have hwCut : w < remainingCountCutoff 6 (nearPrefixProducts b c xs) :=
    minimum_lt_grouped_count_cutoff_at_twelve hP E hm he hDvP (by decide) (by decide)
      hw hwMin hDen hW (hT.trans (by decide))
      (hTail Dv 7 _ hDvContains hDvP hDvCard hDvSmall hLPos
        (hAbsolute.le.trans (by decide : 301 * 10 ^ 29 ≤ 31 * 10 ^ 30)))
  have hwHi := hwCut.trans hAbsolute
  have hwPos := (hP w (Finset.mem_sdiff.mp hw).1).1.pos
  have hwThreshold := threshold_lt_of_balance hDvP hw hwPos hDen hW hAbundance
  have hU : xs.toFinset ⊆ P \ D := fun d hd => hOuter d (List.mem_toFinset.mp hd)
  have hUFloor (d : ℕ) (hd : d ∈ xs.toFinset) : 41000000000000000000 ≤ d :=
    hFloor.le.trans (hpMin d (hU hd))
  have hwOuter : w ∈ P \ (D ∪ xs.toFinset) := by
    rw [hUnion]
    exact hw
  have hwMinimal : ∀ d ∈ P \ (D ∪ xs.toFinset), w ≤ d := by
    simpa only [hUnion] using hwMin
  have hShape := near_sixteen_eighth_successor_shape hP E hm4 he4 hb hc hDP hU hUFloor
    hwOuter hwMinimal hwHi
  have hSeven : (P \ insert w Dv).card ≤ 7 := by
    change (P \ Dv).card ≤ 8 at hEight
    rw [card_sdiff_insert_of_mem hw]
    omega
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, hpList, hqList, hrList,
    hsList, htList, huList, hvList, hpq, hqr, hrs, hst, htu, huv, lt_next hvMin hw,
    hpCut, hqCut, hrCut, hsCut, htCut, huCut, huHi, huThreshold, hT6, hvThreshold, hvCut, hvHi,
    hT, hwThreshold, hwCut, hwHi, hShape, hSeven, hpMin, hqMin, hrMin, hsMin,
    htMin, huMin, hvMin, hwMin⟩

end OMA.Erdos1052Z11NearSixteenEighthCut
