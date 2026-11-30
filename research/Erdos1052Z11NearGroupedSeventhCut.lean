import Erdos1052Z11NearSevenSmallExteriorProduct
import Erdos1052Z11NearGroupedSixthSuccessorShapes
import Erdos1052Z11NearExactTwelveSixthSuccessorShapes
import Erdos1052Z11NearExactTwelveSixthCandidateCases
import Erdos1052Z11NearExactTwelveSeventhThresholds
import Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearGroupedSeventhCut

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
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveFifthThresholds (near_exact_twelve_fifth_threshold)
open OMA.Erdos1052Z11NearExactTwelveSixthSuccessorShapes (near_exact_twelve_sixth_successor_shape)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates sixth_candidate_memberships_of_cut)
open OMA.Erdos1052Z11NearExactTwelveSeventhThresholds (near_exact_twelve_seventh_threshold)
open OMA.Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes (near_sixteen_seventh_successor_shape)
open OMA.Erdos1052Z11EighteenFiveGroupedTail (near_eighteen_five_grouped_tail_cap)
open OMA.Erdos1052Z11NearGroupedCountCuts (minimum_lt_grouped_count_cutoff)
open OMA.Erdos1052Z11NearFourBounds (threshold_lt_of_balance)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open private close_mem_exterior near_five_mem_base_tail from Erdos1052Z11NearSevenSmallExteriorProduct
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts
open private lt_next mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 7500000

/-- The sixth minimum clears its prefix threshold. The narrower sixth
catalog then controls the six-prime prefix and the next threshold. -/
private theorem near_grouped_sixth_threshold_data {n b c p q r s t u : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    let U := ([p, q, r, s, t] : List ℕ).toFinset
    let R₅ := nearPrefixProducts b c [p, q, r, s, t]
    let R₆ := nearPrefixProducts b c [p, q, r, s, t, u]
    p ∈ P \ D → q ∈ P \ insert p D → r ∈ P \ insert q (insert p D) →
    s ∈ P \ insert r (insert q (insert p D)) →
    t ∈ P \ insert s (insert r (insert q (insert p D))) → u ∈ P \ (D ∪ U) →
    p ∈ nearMinimumCandidates b c → q ∈ nearSecondCandidates b c p →
    r ∈ nearThirdCandidates b c p q → s ∈ nearFourthCandidates b c p q r →
    t ∈ nearFifthCandidates b c p q r s → p < q → q < r → r < s → s < t → t < u →
    (∀ x ∈ P \ D, p ≤ x) → (∀ x ∈ P \ (D ∪ U), u ≤ x) →
    lowerThreshold R₅ < u ∧ lowerThreshold R₆ ≤ 17 * 10 ^ 28 ∧
      (u < remainingCountCutoff 6 R₅ → u ∈ nearExactTwelveSixthCandidates b c p q r s t) := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let xs : List ℕ := [p, q, r, s, t]
  let U := xs.toFinset
  let A := D ∪ U
  let R₅ := nearPrefixProducts b c xs
  change p ∈ P \ D → _
  intro hp hq hr hs ht hu hpList hqList hrList hsList htList hpq hqr hrs hst htu hpMin huMin
  change u ∈ P \ A at hu
  change ∀ x ∈ P \ A, u ≤ x at huMin
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hcT : c ∈ P \ C := close_mem_exterior h hb hc hcD
  have hDP : D ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hcT).1 hCoreP
  have hAInsert : A = insert t (insert s (insert r (insert q (insert p D)))) := by
    ext x
    simp [A, U, xs, or_left_comm]
  have hOuter : ∀ x ∈ xs, x ∈ P \ D := near_five_mem_base_tail hp hq hr hs ht
  have hU : U ⊆ P \ D := fun x hx => hOuter x (List.mem_toFinset.mp hx)
  have hAP : A ⊆ P := Finset.union_subset hDP (hU.trans Finset.sdiff_subset)
  have hDistinct : xs.Nodup := by
    simp [xs]
    omega
  obtain ⟨hDen, hW⟩ := near_prefix_products_data hP hb hc hDP hDistinct hOuter
  have huPos := (hP u (Finset.mem_sdiff.mp hu).1).1.pos
  have huAbove : lowerThreshold R₅ < u :=
    threshold_lt_of_balance hAP hu huPos hDen hW (abundance_eq_of_balance hP E)
  have hpFloor : 41000000000000000000 ≤ p :=
    (by decide : 41000000000000000000 ≤ 58922351164924629223).trans
      (near_first_candidate_floor hb hc hpList)
  have hFloor (x : ℕ) (hx : x ∈ U) : 41000000000000000000 ≤ x :=
    hpFloor.trans (hpMin x (hU hx))
  have hT₅ : lowerThreshold R₅ ≤ 8 * 10 ^ 27 :=
    near_exact_twelve_fifth_threshold hb hc hpList hqList hrList hsList htList
  have hMembership (huCut₆ : u < remainingCountCutoff 6 R₅) :
      u ∈ nearExactTwelveSixthCandidates b c p q r s t ∧
        (u < remainingCountCutoff 4 R₅ → u ∈ nearExactTenSixthCandidates b c p q r s t) := by
    have huAbs : u < 481 * 10 ^ 26 :=
      (huCut₆.trans_le (remaining_count_cutoff_mono (k := 6) hT₅)).trans
        (by decide : 6 * (8 * 10 ^ 27 + 2) + 1 < 481 * 10 ^ 26)
    have huShape := near_exact_twelve_sixth_successor_shape hP E hm4 he4 hb hc
      hDP hU hFloor hu huMin huAbs
    exact sixth_candidate_memberships_of_cut h hS hm4 he4 hb hCore hc hcD
      hpq hqr hrs hst htu hp hq hr hs ht (hAInsert ▸ hu) hpMin (hAInsert ▸ huMin)
      hT₅ huAbove huCut₆ huAbs huShape
  have huOld (huCut₄ : u < remainingCountCutoff 4 R₅) :
      u ∈ nearExactTenSixthCandidates b c p q r s t := by
    have hCutLe : remainingCountCutoff 4 R₅ ≤ remainingCountCutoff 6 R₅ :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 4 ≤ 6)) 1
    exact (hMembership (huCut₄.trans_le hCutLe)).2 huCut₄
  exact ⟨huAbove, near_exact_twelve_seventh_threshold hb hc hpList hqList hrList hsList htList htu huOld,
    fun huCut₆ => (hMembership huCut₆).1⟩

/-- Six exterior minima beyond the close prime give a seventh minimum below
the grouped cutoff and determine its possible successor shapes. -/
theorem near_grouped_seventh_cut_of_sixth {n b c p q r s t u : ℕ}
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
    p ∈ P \ D → q ∈ P \ insert p D → r ∈ P \ insert q (insert p D) →
    s ∈ P \ insert r (insert q (insert p D)) →
    t ∈ P \ insert s (insert r (insert q (insert p D))) → u ∈ P \ (D ∪ U₅) →
    p ∈ nearMinimumCandidates b c → q ∈ nearSecondCandidates b c p →
    r ∈ nearThirdCandidates b c p q → s ∈ nearFourthCandidates b c p q r →
    t ∈ nearFifthCandidates b c p q r s →
    p < q → q < r → r < s → s < t → t < u → u < 10 ^ 29 →
    (∀ x ∈ P \ D, p ≤ x) → (∀ x ∈ P \ (D ∪ U₅), u ≤ x) →
    ∃ v ∈ P \ (D ∪ U₆), u < v ∧ v < 1191 * 10 ^ 27 ∧
      (∀ x ∈ P \ (D ∪ U₆), v ≤ x) ∧
      ((∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 99 ∧ j ≤ 28 ∧ F ⊆ availableFactors b c ∧
        F.card ≤ 3 ∧ v + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
      (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 34 ∧ j ≤ 9 ∧ d ∈ U₆ ∧ v + 1 = 2 ^ a * 11 ^ j * d) ∨
      (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 5 ∧ j ≤ 1 ∧ d ∈ U₆ ∧ f ∈ availableFactors b c ∧
        f ≤ 3429742051 ∧ v + 1 = 2 ^ a * 11 ^ j * d * f)) := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let G := (P \ C).filter (fun p => 10 ^ 45 < p)
  let xs₅ : List ℕ := [p, q, r, s, t]
  let xs₆ := xs₅ ++ [u]
  let U₅ := xs₅.toFinset
  let U₆ := xs₆.toFinset
  let A₅ := D ∪ U₅
  let A₆ := D ∪ U₆
  change p ∈ P \ D → _
  intro hp hq hr hs ht hu hpList hqList hrList hsList htList hpq hqr hrs hst htu huHi hpMin huMin
  change u ∈ P \ A₅ at hu
  change ∀ x ∈ P \ A₅, u ≤ x at huMin
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hcT : c ∈ P \ C := close_mem_exterior h hb hc hcD
  have hcP := (Finset.mem_sdiff.mp hcT).1
  have hDP : D ⊆ P := Finset.insert_subset hcP hCoreP
  have hDA₅ : D ⊆ A₅ := Finset.subset_union_left
  have hDA₆ : D ⊆ A₆ := Finset.subset_union_left
  have hA₆Insert : A₆ = insert u A₅ := by
    ext x
    simp [A₆, A₅, U₆, U₅, xs₆, List.toFinset_append]
  have hOuter₅ : ∀ x ∈ xs₅, x ∈ P \ D := near_five_mem_base_tail hp hq hr hs ht
  have hOuter₆ (x : ℕ) (hx : x ∈ xs₆) : x ∈ P \ D := by
    rcases List.mem_append.mp hx with hxOld | hxLast
    · exact hOuter₅ x hxOld
    · obtain rfl := List.mem_singleton.mp hxLast
      exact mem_base_tail hDA₅ hu
  have hU₆ : U₆ ⊆ P \ D := fun x hx => hOuter₆ x (List.mem_toFinset.mp hx)
  have hA₆P : A₆ ⊆ P := Finset.union_subset hDP (hU₆.trans Finset.sdiff_subset)
  have hDistinct₆ : xs₆.Nodup := by
    simp [xs₆, xs₅]
    omega
  have hA₆Card : A₆.card = D.card + 6 :=
    (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxD hxU =>
      (Finset.mem_sdiff.mp (hU₆ hxU)).2 hxD)).trans
      (congrArg (D.card + ·) (List.toFinset_card_of_nodup hDistinct₆))
  let R₆ := nearPrefixProducts b c xs₆
  obtain ⟨hDen₆, hW₆⟩ := near_prefix_products_data hP hb hc hDP hDistinct₆ hOuter₆
  have hpFloor : 41000000000000000000 ≤ p :=
    (by decide : 41000000000000000000 ≤ 58922351164924629223).trans
      (near_first_candidate_floor hb hc hpList)
  have hFloor₆ (x : ℕ) (hx : x ∈ U₆) : 41000000000000000000 ≤ x :=
    hpFloor.trans (hpMin x (hU₆ hx))
  have hT₆ : lowerThreshold R₆ ≤ 17 * 10 ^ 28 :=
    (near_grouped_sixth_threshold_data h hS hm4 he4 hb hCore hc hcD
      hp hq hr hs ht hu hpList hqList hrList hsList htList hpq hqr hrs hst htu hpMin huMin).2.1
  have hcSmall : c ≤ 10 ^ 45 := (close_prime_bounds hc).2.1.trans (by decide +kernel)
  have huSmall : u ≤ 10 ^ 45 := huHi.le.trans (by decide +kernel)
  have hShort (x : ℕ) (hx : x ∈ A₆ \ D) : x ≤ 10 ^ 45 := by
    obtain ⟨hxA₆, hxNotD⟩ := Finset.mem_sdiff.mp hx
    have hxList := List.mem_toFinset.mp ((Finset.mem_union.mp hxA₆).resolve_left hxNotD)
    change x ∈ ([p, q, r, s, t, u] : List ℕ) at hxList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxList
    rcases hxList with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hFive : 5 ≤ G.card := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hNonempty : (P \ A₆).Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < G.card)
    obtain ⟨hxT, hxBig⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxP, hxNotC⟩ := Finset.mem_sdiff.mp hxT
    have hxNotD : x ∉ D := fun hxD =>
      (Finset.mem_insert.mp hxD).elim (fun hEq => hxBig.not_ge (hEq.symm ▸ hcSmall)) hxNotC
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxP, fun hxA =>
      hxBig.not_ge (hShort x (Finset.mem_sdiff.mpr ⟨hxA, hxNotD⟩))⟩⟩
  let v := (P \ A₆).min' hNonempty
  have hv : v ∈ P \ A₆ := Finset.min'_mem _ hNonempty
  have hvMin (x : ℕ) (hx : x ∈ P \ A₆) : v ≤ x := Finset.min'_le _ x hx
  let L := remainingCountCutoff 7 R₆
  have hLPos : 0 < L := by unfold L remainingCountCutoff; omega
  have hLHi : L < 1191 * 10 ^ 27 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 7 (Nat.add_le_add_right hT₆ 2)) 1).trans_lt
      (by decide : 7 * (17 * 10 ^ 28 + 2) + 1 < 1191 * 10 ^ 27)
  have hGroup (hFloor : ∀ x ∈ P \ A₆, L ≤ x) : (∏ x ∈ P \ A₆, W x) ≤ W L ^ 7 :=
    near_eighteen_five_grouped_tail_cap (j := 6) hCount hFive hcT hcSmall
      hDA₆ hA₆P hA₆Card hShort hLPos (hLHi.le.trans (by decide +kernel)) hFloor
  have hm := (near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  have hvCut : v < L :=
    minimum_lt_grouped_count_cutoff hP E hm he hA₆P (by decide) (by decide)
      hv hvMin hDen₆ hW₆ (hT₆.trans (by decide)) hGroup
  have hvHi : v < 1191 * 10 ^ 27 := hvCut.trans hLHi
  have hvShape := near_sixteen_seventh_successor_shape hP E hm4 he4 hb hc
    hDP hU₆ hFloor₆ hv hvMin hvHi
  exact ⟨v, hv, lt_next huMin (hA₆Insert ▸ hv), hvHi, hvMin, hvShape⟩

end OMA.Erdos1052Z11NearGroupedSeventhCut
