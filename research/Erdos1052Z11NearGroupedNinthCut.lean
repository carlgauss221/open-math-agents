import Erdos1052Z11NearGroupedEighthCut
import Erdos1052Z11NearSixteenNinthThreshold
import Erdos1052Z11NearExactTwelveCertifiedClosure
import Erdos1052Z11NearExactTwelveEighthSuccessorShapes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearGroupedNinthCut

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_bounds)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearExactTwelveEighthSuccessorShapes
  (near_exact_twelve_eighth_successor_shape)
open OMA.Erdos1052Z11NearExactTwelveCertifiedClosure (eighth_critical_windows)
open OMA.Erdos1052Z11NearSixteenNinthThreshold (near_sixteen_ninth_threshold)
open OMA.Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes
  (near_sixteen_ninth_successor_shape)
open OMA.Erdos1052Z11EighteenFiveGroupedTail (near_eighteen_five_grouped_tail_cap)
open OMA.Erdos1052Z11NearExtendedGroupedCountCuts
  (minimum_lt_grouped_count_cutoff_through_10_pow_37)
open OMA.Erdos1052Z11NearFourBounds (threshold_lt_of_balance)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open private append_exterior_membership near_grouped_seventh_threshold_data
  from Erdos1052Z11NearGroupedEighthCut
open private close_mem_exterior near_five_mem_base_tail from Erdos1052Z11NearSevenSmallExteriorProduct
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts
open private threshold_after_eight_of_window from Erdos1052Z11NearExactTwelveNinthCut
open private lt_next from Erdos1052Z11ExcludeNearExactSix
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 25000
set_option maxHeartbeats 7500000

/-- With the close prime and eight ordered exterior primes fixed, the verified
windows and grouped tail bound locate the ninth minimum and its successor shapes. -/
theorem near_grouped_ninth_cut_of_eighth {n b c p q r s t u v w : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    let U₅ := ([p, q, r, s, t] : List ℕ).toFinset
    let U₆ := ([p, q, r, s, t, u] : List ℕ).toFinset
    let U₇ := ([p, q, r, s, t, u, v] : List ℕ).toFinset
    let U₈ := ([p, q, r, s, t, u, v, w] : List ℕ).toFinset
    p ∈ P \ D → q ∈ P \ insert p D → r ∈ P \ insert q (insert p D) →
    s ∈ P \ insert r (insert q (insert p D)) →
    t ∈ P \ insert s (insert r (insert q (insert p D))) →
    u ∈ P \ (D ∪ U₅) → v ∈ P \ (D ∪ U₆) → w ∈ P \ (D ∪ U₇) →
    p ∈ nearMinimumCandidates b c → q ∈ nearSecondCandidates b c p →
    r ∈ nearThirdCandidates b c p q → s ∈ nearFourthCandidates b c p q r →
    t ∈ nearFifthCandidates b c p q r s →
    p < q → q < r → r < s → s < t → t < u → u < v → v < w →
    u < 10 ^ 29 → v < 1191 * 10 ^ 27 → w < 301 * 10 ^ 29 →
    (∀ x ∈ P \ D, p ≤ x) → (∀ x ∈ P \ (D ∪ U₅), u ≤ x) →
    (∀ x ∈ P \ (D ∪ U₆), v ≤ x) → (∀ x ∈ P \ (D ∪ U₇), w ≤ x) →
    ∃ z ∈ P \ (D ∪ U₈), w < z ∧ z < 5 * 10 ^ 37 + 15 ∧
      (∀ x ∈ P \ (D ∪ U₈), z ≤ x) ∧
      ((∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 125 ∧ j ≤ 36 ∧ F ⊆ availableFactors b c ∧
        F.card ≤ 4 ∧ z + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
      (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 60 ∧ j ≤ 17 ∧ d ∈ U₈ ∧ z + 1 = 2 ^ a * 11 ^ j * d) ∨
      (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 30 ∧ j ≤ 8 ∧ d ∈ U₈ ∧ f ∈ availableFactors b c ∧
        f ≤ b ∧ z + 1 = 2 ^ a * 11 ^ j * d * f)) := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let G := (P \ C).filter (fun x => 10 ^ 45 < x)
  let xs₅ : List ℕ := [p, q, r, s, t]
  let xs₆ := xs₅ ++ [u]
  let xs₇ := xs₆ ++ [v]
  let xs₈ := xs₇ ++ [w]
  let A₇ := D ∪ xs₇.toFinset
  let A₈ := D ∪ xs₈.toFinset
  change p ∈ P \ D → _
  intro hp hq hr hs ht hu hv hw hpList hqList hrList hsList htList hpq hqr hrs hst htu huv hvw
    _huHi _hvHi hwHi hpMin huMin hvMin hwMin
  change w ∈ P \ A₇ at hw
  change ∀ x ∈ P \ A₇, w ≤ x at hwMin
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hcT : c ∈ P \ C := close_mem_exterior h hb hc hcD
  have hcP := (Finset.mem_sdiff.mp hcT).1
  have hDP : D ⊆ P := Finset.insert_subset hcP hCoreP
  have hA₈Insert : A₈ = insert w A₇ := by
    ext x
    simp [A₈, A₇, xs₈, List.toFinset_append]
  have hOuter₅ : ∀ x ∈ xs₅, x ∈ P \ D := near_five_mem_base_tail hp hq hr hs ht
  have hOuter₆ : ∀ x ∈ xs₆, x ∈ P \ D := append_exterior_membership hOuter₅ hu
  have hOuter₇ : ∀ x ∈ xs₇, x ∈ P \ D := append_exterior_membership hOuter₆ hv
  have hOuter₈ : ∀ x ∈ xs₈, x ∈ P \ D := append_exterior_membership hOuter₇ hw
  have hU₇ : xs₇.toFinset ⊆ P \ D := fun x hx => hOuter₇ x (List.mem_toFinset.mp hx)
  have hU₈ : xs₈.toFinset ⊆ P \ D := fun x hx => hOuter₈ x (List.mem_toFinset.mp hx)
  have hA₇P : A₇ ⊆ P := Finset.union_subset hDP (hU₇.trans Finset.sdiff_subset)
  have hA₈P : A₈ ⊆ P := Finset.union_subset hDP (hU₈.trans Finset.sdiff_subset)
  have hOrder₈ : xs₈.Pairwise (· < ·) := by
    simp [xs₈, xs₇, xs₆, xs₅]
    omega
  have hDistinct₇ : xs₇.Nodup := (List.pairwise_append.mp hOrder₈).1.imp fun hlt => hlt.ne
  have hDistinct₈ : xs₈.Nodup := hOrder₈.imp fun hlt => hlt.ne
  have hA₈Card : A₈.card = D.card + 8 :=
    (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxD hxU =>
      (Finset.mem_sdiff.mp (hU₈ hxU)).2 hxD)).trans
      (congrArg (D.card + ·) (List.toFinset_card_of_nodup hDistinct₈))
  let R₇ := nearPrefixProducts b c xs₇
  let R₈ := nearPrefixProducts b c xs₈
  obtain ⟨hDen₇, hW₇⟩ := near_prefix_products_data hP hb hc hDP hDistinct₇ hOuter₇
  obtain ⟨hDen₈, hW₈⟩ := near_prefix_products_data hP hb hc hDP hDistinct₈ hOuter₈
  obtain ⟨huAbove, hvAbove, hT₆, hT₇, huList, hvList⟩ :=
    near_grouped_seventh_threshold_data h hS hm4 he4 hb hCore hc hcD
      hp hq hr hs ht hu hv hpList hqList hrList hsList htList hpq hqr hrs hst htu huv hpMin huMin hvMin
  have hwPrime := (hP w (Finset.mem_sdiff.mp hw).1).1
  have hwAbove : lowerThreshold R₇ < w := threshold_lt_of_balance hA₇P hw hwPrime.pos
    hDen₇ hW₇ (abundance_eq_of_balance hP E)
  have hpFloor : 41000000000000000000 ≤ p :=
    (by decide : 41000000000000000000 ≤ 58922351164924629223).trans
      (near_first_candidate_floor hb hc hpList)
  have hFloor₇ (x : ℕ) (hx : x ∈ xs₇.toFinset) : 41000000000000000000 ≤ x :=
    hpFloor.trans (hpMin x (hU₇ hx))
  have hFloor₈ (x : ℕ) (hx : x ∈ xs₈.toFinset) : 41000000000000000000 ≤ x :=
    hpFloor.trans (hpMin x (hU₈ hx))
  have hwFloor : 41000000000000000000 < w :=
    hpFloor.trans_lt (hpq.trans (hqr.trans (hrs.trans (hst.trans (htu.trans (huv.trans hvw))))))
  have hT₈ : lowerThreshold R₈ ≤ 10 ^ 37 :=
    near_sixteen_ninth_threshold hb hc hpList hqList hrList hsList htList
      htu huv hvw huAbove hvAbove hwAbove hT₆ hT₇ huList hvList
      (fun hpOld hqOld hrOld hsOld htOld _ _ hwOld huMem hvMem => by
        have hwOldHi : w < 201 * 10 ^ 29 :=
          (hwOld.trans_le (remaining_count_cutoff_mono (k := 4) hT₇)).trans
            (by decide : 4 * (5 * 10 ^ 30 + 2) + 1 < 201 * 10 ^ 29)
        have hwOldShape := near_exact_twelve_eighth_successor_shape hP E hm4 he4 hb hc hDP
          hU₇ hFloor₇ hw hwMin hwOldHi
        exact threshold_after_eight_of_window hb hc hpList hqList hrList hsList htList huMem hvMem hT₇ hOrder₈
          (fun hpK hqK hrK hsK htK huK hvK =>
            eighth_critical_windows hb hc hpList hqList hrList hsList htList huMem hvMem
              ⟨hpOld, hqOld, hrOld, hsOld, htOld⟩ hT₆ hT₇ (max_lt_iff.mpr ⟨hvw, hwAbove⟩)
              hwFloor hwOldHi hwOld hwPrime hwOldShape ⟨hpK, hqK, hrK, hsK, htK, huK, hvK⟩))
  have hcSmall : c ≤ 10 ^ 45 := (close_prime_bounds hc).2.1.trans (by decide +kernel)
  have hwSmall : w ≤ 10 ^ 45 := hwHi.le.trans (by decide +kernel)
  have hShort (x : ℕ) (hx : x ∈ A₈ \ D) : x ≤ 10 ^ 45 := by
    obtain ⟨hxA₈, hxNotD⟩ := Finset.mem_sdiff.mp hx
    have hxList := List.mem_toFinset.mp ((Finset.mem_union.mp hxA₈).resolve_left hxNotD)
    rcases List.mem_append.mp hxList with hxOld | hxLast
    · exact ((List.pairwise_append.mp hOrder₈).2.2 x hxOld w (List.mem_singleton_self w)).le.trans hwSmall
    · obtain rfl := List.mem_singleton.mp hxLast
      exact hwSmall
  have hFive : 5 ≤ G.card := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hNonempty : (P \ A₈).Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp ((by decide : 0 < 5).trans_le hFive)
    obtain ⟨hxT, hxBig⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxP, hxNotC⟩ := Finset.mem_sdiff.mp hxT
    have hxNotD : x ∉ D := fun hxD =>
      (Finset.mem_insert.mp hxD).elim (fun hEq => hxBig.not_ge (hEq.symm ▸ hcSmall)) hxNotC
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxP, fun hxA =>
      hxBig.not_ge (hShort x (Finset.mem_sdiff.mpr ⟨hxA, hxNotD⟩))⟩⟩
  let z := (P \ A₈).min' hNonempty
  have hz : z ∈ P \ A₈ := Finset.min'_mem _ hNonempty
  have hzMin (x : ℕ) (hx : x ∈ P \ A₈) : z ≤ x := Finset.min'_le _ x hx
  let L := remainingCountCutoff 5 R₈
  have hLPos : 0 < L := by unfold L remainingCountCutoff; omega
  have hLHi : L ≤ 5 * 10 ^ 37 + 15 :=
    (remaining_count_cutoff_mono (k := 5) hT₈).trans
      (by decide : 5 * (10 ^ 37 + 2) + 1 ≤ 5 * 10 ^ 37 + 15)
  have hGroup (hFloor : ∀ x ∈ P \ A₈, L ≤ x) : (∏ x ∈ P \ A₈, W x) ≤ W L ^ 5 :=
    near_eighteen_five_grouped_tail_cap (j := 8) hCount hFive hcT hcSmall
      Finset.subset_union_left hA₈P hA₈Card hShort hLPos
      (hLHi.trans (by decide +kernel)) hFloor
  have hm := (near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  have hzCut : z < L :=
    minimum_lt_grouped_count_cutoff_through_10_pow_37 (k := 5) (R := R₈)
      hP E hm he hA₈P (by decide) (by decide) hz hzMin hDen₈ hW₈ hT₈ hGroup
  have hzHi := hzCut.trans_le hLHi
  have hzShape := near_sixteen_ninth_successor_shape hP E hm4 he4 hb hc hDP
    hU₈ hFloor₈ hz hzMin (hzHi.trans (by decide))
  exact ⟨z, hz, lt_next hwMin (hA₈Insert ▸ hz), hzHi, hzMin, hzShape⟩

end OMA.Erdos1052Z11NearGroupedNinthCut
