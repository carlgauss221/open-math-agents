import Erdos1052Z11NearGroupedSeventhCut
import Erdos1052Z11NearSixteenEighthThreshold
import Erdos1052Z11NearExactTwelveSeventhSuccessorShapes
import Erdos1052Z11NearExactTwelveSeventhCandidateCases
import Erdos1052Z11NearExtendedGroupedCountCuts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearGroupedEighthCut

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
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases
  (nearExactTwelveSeventhCandidates seventh_catalog_of_successor_shape)
open OMA.Erdos1052Z11NearExactTwelveSeventhSuccessorShapes
  (near_exact_twelve_seventh_successor_shape)
open OMA.Erdos1052Z11NearSixteenEighthThreshold (near_sixteen_eighth_threshold)
open OMA.Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes
  (near_sixteen_eighth_successor_shape)
open OMA.Erdos1052Z11EighteenFiveGroupedTail (near_eighteen_five_grouped_tail_cap)
open OMA.Erdos1052Z11NearExtendedGroupedCountCuts
  (minimum_lt_grouped_count_cutoff_through_10_pow_37)
open OMA.Erdos1052Z11NearFourBounds (threshold_lt_of_balance)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open private near_grouped_sixth_threshold_data from Erdos1052Z11NearGroupedSeventhCut
open private close_mem_exterior near_five_mem_base_tail from Erdos1052Z11NearSevenSmallExteriorProduct
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts
open private lt_next mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 7500000

/-- An exterior prime can be appended to an exterior list when it lies in the
complement of the enlarged prefix. -/
private theorem append_exterior_membership {P D : Finset ℕ} {xs : List ℕ} {a : ℕ}
    (hOutside : ∀ x ∈ xs, x ∈ P \ D) (ha : a ∈ P \ (D ∪ xs.toFinset)) :
    ∀ x ∈ xs ++ [a], x ∈ P \ D := by
  intro x hx
  rcases List.mem_append.mp hx with hxOld | hxNew
  · exact hOutside x hxOld
  · obtain rfl := List.mem_singleton.mp hxNew
    exact mem_base_tail Finset.subset_union_left ha

/-- The sixth and seventh minima bound the thresholds for the next stages.
The catalog conclusions apply on the narrower windows used in those checks. -/
private theorem near_grouped_seventh_threshold_data {n b c p q r s t u v : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    let U₅ := ([p, q, r, s, t] : List ℕ).toFinset
    let U₆ := ([p, q, r, s, t, u] : List ℕ).toFinset
    let R₅ := nearPrefixProducts b c [p, q, r, s, t]
    let R₆ := nearPrefixProducts b c [p, q, r, s, t, u]
    let R₇ := nearPrefixProducts b c [p, q, r, s, t, u, v]
    p ∈ P \ D → q ∈ P \ insert p D → r ∈ P \ insert q (insert p D) →
    s ∈ P \ insert r (insert q (insert p D)) →
    t ∈ P \ insert s (insert r (insert q (insert p D))) →
    u ∈ P \ (D ∪ U₅) → v ∈ P \ (D ∪ U₆) →
    p ∈ nearMinimumCandidates b c → q ∈ nearSecondCandidates b c p →
    r ∈ nearThirdCandidates b c p q → s ∈ nearFourthCandidates b c p q r →
    t ∈ nearFifthCandidates b c p q r s →
    p < q → q < r → r < s → s < t → t < u → u < v →
    (∀ x ∈ P \ D, p ≤ x) → (∀ x ∈ P \ (D ∪ U₅), u ≤ x) → (∀ x ∈ P \ (D ∪ U₆), v ≤ x) →
    lowerThreshold R₅ < u ∧ lowerThreshold R₆ < v ∧
      lowerThreshold R₆ ≤ 17 * 10 ^ 28 ∧ lowerThreshold R₇ ≤ 5 * 10 ^ 30 ∧
      (u < remainingCountCutoff 6 R₅ → u ∈ nearExactTwelveSixthCandidates b c p q r s t) ∧
      (v < remainingCountCutoff 5 R₆ → v ∈ nearExactTwelveSeventhCandidates b c p q r s t u) := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let xs₅ : List ℕ := [p, q, r, s, t]
  let xs₆ := xs₅ ++ [u]
  let A₅ := D ∪ xs₅.toFinset
  let A₆ := D ∪ xs₆.toFinset
  change p ∈ P \ D → _
  intro hp hq hr hs ht hu hv hpList hqList hrList hsList htList hpq hqr hrs hst htu huv
    hpMin huMin hvMin
  change u ∈ P \ A₅ at hu
  change ∀ x ∈ P \ A₅, u ≤ x at huMin
  change v ∈ P \ A₆ at hv
  change ∀ x ∈ P \ A₆, v ≤ x at hvMin
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hcT : c ∈ P \ C := close_mem_exterior h hb hc hcD
  have hcP := (Finset.mem_sdiff.mp hcT).1
  have hDP : D ⊆ P := Finset.insert_subset hcP hCoreP
  have hOuter₅ : ∀ x ∈ xs₅, x ∈ P \ D := near_five_mem_base_tail hp hq hr hs ht
  have hOuter₆ : ∀ x ∈ xs₆, x ∈ P \ D := append_exterior_membership hOuter₅ hu
  have hU₆ : xs₆.toFinset ⊆ P \ D := fun x hx => hOuter₆ x (List.mem_toFinset.mp hx)
  have hA₆P : A₆ ⊆ P := Finset.union_subset hDP (hU₆.trans Finset.sdiff_subset)
  have hDistinct₆ : xs₆.Nodup := by
    simp [xs₆, xs₅]
    omega
  let R₆ := nearPrefixProducts b c xs₆
  obtain ⟨hDen₆, hW₆⟩ := near_prefix_products_data hP hb hc hDP hDistinct₆ hOuter₆
  obtain ⟨huAbove, hT₆, huList⟩ := near_grouped_sixth_threshold_data h hS hm4 he4 hb hCore hc hcD
    hp hq hr hs ht hu hpList hqList hrList hsList htList hpq hqr hrs hst htu hpMin huMin
  have hvAbove : lowerThreshold R₆ < v := threshold_lt_of_balance hA₆P hv
    (hP v (Finset.mem_sdiff.mp hv).1).1.pos hDen₆ hW₆ (abundance_eq_of_balance hP E)
  have hpFloor : 41000000000000000000 ≤ p :=
    (by decide : 41000000000000000000 ≤ 58922351164924629223).trans
      (near_first_candidate_floor hb hc hpList)
  have hFloor₆ (x : ℕ) (hx : x ∈ xs₆.toFinset) : 41000000000000000000 ≤ x :=
    hpFloor.trans (hpMin x (hU₆ hx))
  have hvFloor : 41000000000000000000 < v :=
    hpFloor.trans_lt (hpq.trans (hqr.trans (hrs.trans (hst.trans (htu.trans huv)))))
  have hvList (hvOldCut : v < remainingCountCutoff 5 R₆) :
      v ∈ nearExactTwelveSeventhCandidates b c p q r s t u := by
    have hvOldHi : v < 851 * 10 ^ 27 :=
      (hvOldCut.trans_le (remaining_count_cutoff_mono (k := 5) hT₆)).trans
        (by decide : 5 * (17 * 10 ^ 28 + 2) + 1 < 851 * 10 ^ 27)
    have hvOldShape := near_exact_twelve_seventh_successor_shape hP E hm4 he4 hb hc hDP
      hU₆ hFloor₆ hv hvMin hvOldHi
    exact seventh_catalog_of_successor_shape hP E (by simp) hb hc hDP
      (hU₆.trans Finset.sdiff_subset) hv hvFloor huv hvAbove hvOldCut hvOldHi hvOldShape
  exact ⟨huAbove, hvAbove, hT₆,
    near_sixteen_eighth_threshold hb hc hpList hqList hrList hsList htList htu huv
      huAbove hvAbove hT₆ huList hvList, huList, hvList⟩

/-- Seven ordered exterior primes beyond a close prime yield an eighth minimum
below the grouped cutoff with the corresponding successor shapes. -/
theorem near_grouped_eighth_cut_of_seventh {n b c p q r s t u v : ℕ}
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
    p ∈ P \ D → q ∈ P \ insert p D → r ∈ P \ insert q (insert p D) →
    s ∈ P \ insert r (insert q (insert p D)) →
    t ∈ P \ insert s (insert r (insert q (insert p D))) →
    u ∈ P \ (D ∪ U₅) → v ∈ P \ (D ∪ U₆) →
    p ∈ nearMinimumCandidates b c → q ∈ nearSecondCandidates b c p →
    r ∈ nearThirdCandidates b c p q → s ∈ nearFourthCandidates b c p q r →
    t ∈ nearFifthCandidates b c p q r s →
    p < q → q < r → r < s → s < t → t < u → u < v → u < 10 ^ 29 → v < 1191 * 10 ^ 27 →
    (∀ x ∈ P \ D, p ≤ x) → (∀ x ∈ P \ (D ∪ U₅), u ≤ x) → (∀ x ∈ P \ (D ∪ U₆), v ≤ x) →
    ∃ w ∈ P \ (D ∪ U₇), v < w ∧ w < 301 * 10 ^ 29 ∧
      (∀ x ∈ P \ (D ∪ U₇), w ≤ x) ∧
      ((∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 104 ∧ j ≤ 29 ∧ F ⊆ availableFactors b c ∧
        F.card ≤ 3 ∧ w + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
      (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 39 ∧ j ≤ 11 ∧ d ∈ U₇ ∧ w + 1 = 2 ^ a * 11 ^ j * d) ∨
      (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 9 ∧ j ≤ 2 ∧ d ∈ U₇ ∧ f ∈ availableFactors b c ∧
        f ≤ 165030587263 ∧ w + 1 = 2 ^ a * 11 ^ j * d * f)) := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let G := (P \ C).filter (fun x => 10 ^ 45 < x)
  let xs₅ : List ℕ := [p, q, r, s, t]
  let xs₆ := xs₅ ++ [u]
  let xs₇ := xs₆ ++ [v]
  let A₅ := D ∪ xs₅.toFinset
  let A₆ := D ∪ xs₆.toFinset
  let A₇ := D ∪ xs₇.toFinset
  change p ∈ P \ D → _
  intro hp hq hr hs ht hu hv hpList hqList hrList hsList htList hpq hqr hrs hst htu huv
    _huHi hvHi hpMin huMin hvMin
  change u ∈ P \ A₅ at hu
  change ∀ x ∈ P \ A₅, u ≤ x at huMin
  change v ∈ P \ A₆ at hv
  change ∀ x ∈ P \ A₆, v ≤ x at hvMin
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hcT : c ∈ P \ C := close_mem_exterior h hb hc hcD
  have hcP := (Finset.mem_sdiff.mp hcT).1
  have hDP : D ⊆ P := Finset.insert_subset hcP hCoreP
  have hA₇Insert : A₇ = insert v A₆ := by
    ext x
    simp [A₇, A₆, xs₇, List.toFinset_append]
  have hOuter₅ : ∀ x ∈ xs₅, x ∈ P \ D := near_five_mem_base_tail hp hq hr hs ht
  have hOuter₆ : ∀ x ∈ xs₆, x ∈ P \ D := append_exterior_membership hOuter₅ hu
  have hOuter₇ : ∀ x ∈ xs₇, x ∈ P \ D := append_exterior_membership hOuter₆ hv
  have hU₇ : xs₇.toFinset ⊆ P \ D := fun x hx => hOuter₇ x (List.mem_toFinset.mp hx)
  have hA₇P : A₇ ⊆ P := Finset.union_subset hDP (hU₇.trans Finset.sdiff_subset)
  have hOrder₇ : xs₇.Pairwise (· < ·) := by
    simp [xs₇, xs₆, xs₅]
    omega
  have hDistinct₇ : xs₇.Nodup := hOrder₇.imp fun hlt => hlt.ne
  have hA₇Card : A₇.card = D.card + 7 :=
    (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxD hxU =>
      (Finset.mem_sdiff.mp (hU₇ hxU)).2 hxD)).trans
      (congrArg (D.card + ·) (List.toFinset_card_of_nodup hDistinct₇))
  let R₇ := nearPrefixProducts b c xs₇
  obtain ⟨hDen₇, hW₇⟩ := near_prefix_products_data hP hb hc hDP hDistinct₇ hOuter₇
  obtain ⟨_, _, _, hT₇, _, _⟩ := near_grouped_seventh_threshold_data h hS hm4 he4 hb hCore hc hcD
    hp hq hr hs ht hu hv hpList hqList hrList hsList htList hpq hqr hrs hst htu huv hpMin huMin hvMin
  have hpFloor : 41000000000000000000 ≤ p :=
    (by decide : 41000000000000000000 ≤ 58922351164924629223).trans
      (near_first_candidate_floor hb hc hpList)
  have hFloor₇ (x : ℕ) (hx : x ∈ xs₇.toFinset) : 41000000000000000000 ≤ x :=
    hpFloor.trans (hpMin x (hU₇ hx))
  have hcSmall : c ≤ 10 ^ 45 := (close_prime_bounds hc).2.1.trans (by decide +kernel)
  have hvSmall : v ≤ 10 ^ 45 := hvHi.le.trans (by decide +kernel)
  have hShort (x : ℕ) (hx : x ∈ A₇ \ D) : x ≤ 10 ^ 45 := by
    obtain ⟨hxA₇, hxNotD⟩ := Finset.mem_sdiff.mp hx
    have hxList := List.mem_toFinset.mp ((Finset.mem_union.mp hxA₇).resolve_left hxNotD)
    rcases List.mem_append.mp hxList with hxOld | hxLast
    · exact ((List.pairwise_append.mp hOrder₇).2.2 x hxOld v (List.mem_singleton_self v)).le.trans hvSmall
    · obtain rfl := List.mem_singleton.mp hxLast
      exact hvSmall
  have hFive : 5 ≤ G.card := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hNonempty : (P \ A₇).Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp ((by decide : 0 < 5).trans_le hFive)
    obtain ⟨hxT, hxBig⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxP, hxNotC⟩ := Finset.mem_sdiff.mp hxT
    have hxNotD : x ∉ D := fun hxD =>
      (Finset.mem_insert.mp hxD).elim (fun hEq => hxBig.not_ge (hEq.symm ▸ hcSmall)) hxNotC
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxP, fun hxA =>
      hxBig.not_ge (hShort x (Finset.mem_sdiff.mpr ⟨hxA, hxNotD⟩))⟩⟩
  let w := (P \ A₇).min' hNonempty
  have hw : w ∈ P \ A₇ := Finset.min'_mem _ hNonempty
  have hwMin (x : ℕ) (hx : x ∈ P \ A₇) : w ≤ x := Finset.min'_le _ x hx
  let L := remainingCountCutoff 6 R₇
  have hLPos : 0 < L := by unfold L remainingCountCutoff; omega
  have hLHi : L < 301 * 10 ^ 29 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.add_le_add_right hT₇ 2)) 1).trans_lt
      (by decide : 6 * (5 * 10 ^ 30 + 2) + 1 < 301 * 10 ^ 29)
  have hGroup (hFloor : ∀ x ∈ P \ A₇, L ≤ x) : (∏ x ∈ P \ A₇, W x) ≤ W L ^ 6 :=
    near_eighteen_five_grouped_tail_cap (j := 7) hCount hFive hcT hcSmall
      Finset.subset_union_left hA₇P hA₇Card hShort hLPos
      (hLHi.le.trans (by decide +kernel)) hFloor
  have hm := (near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  have hwCut : w < L :=
    minimum_lt_grouped_count_cutoff_through_10_pow_37 (k := 6) (R := R₇)
      hP E hm he hA₇P (by decide) (by decide) hw hwMin hDen₇ hW₇
      (hT₇.trans (by decide)) hGroup
  have hwHi := hwCut.trans hLHi
  have hwShape := near_sixteen_eighth_successor_shape hP E hm4 he4 hb hc hDP
    hU₇ hFloor₇ hw hwMin hwHi
  exact ⟨w, hw, lt_next hvMin (hA₇Insert ▸ hw), hwHi, hwMin, hwShape⟩

end OMA.Erdos1052Z11NearGroupedEighthCut
