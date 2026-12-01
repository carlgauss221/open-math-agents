import Erdos1052Z11Core45FiveLargeAtEighteen
import Erdos1052Z11NearFifthCandidateCases
import Erdos1052Z11NearExactTwelveFifthThresholds
import Erdos1052Z11NearExactTenSixthSupport
import Erdos1052Z11NearGroupedCountCuts
import Erdos1052Z11NearSixteenTwelveWithClose
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSevenSmallExteriorProduct

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11EighteenFiveGroupedTail (near_eighteen_five_grouped_tail_cap)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates near_fifth_exterior_cases)
open OMA.Erdos1052Z11NearFifthExterior (closeFifthLimit)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearSecondData (closeSecondLimit)
open OMA.Erdos1052Z11NearSecondChecks (near_second_checks)
open OMA.Erdos1052Z11NearThirdData (closeThirdLimit)
open OMA.Erdos1052Z11NearThirdChecks (near_third_checks)
open OMA.Erdos1052Z11NearFourthExterior (closeFourthLimit nearFourthCandidates)
open OMA.Erdos1052Z11NearFourthThresholds (near_fourth_threshold_bounds)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearExactTwelveFifthThresholds (near_exact_twelve_fifth_threshold)
open OMA.Erdos1052Z11NearGroupedCountCuts (minimum_lt_grouped_count_cutoff)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_bounds)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open private mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 14000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1024

private theorem close_mem_exterior {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    c ∈ P \ coreWith2179742219647188991 b := by
  dsimp only
  obtain ⟨hcCore, hc2, hc11⟩ := near_core_data hb hc
  refine Finset.mem_sdiff.mpr ⟨?_, hcCore⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩

private theorem near_five_mem_base_tail {P D : Finset ℕ} {p q r s t : ℕ}
    (hp : p ∈ P \ D) (hq : q ∈ P \ insert p D)
    (hr : r ∈ P \ insert q (insert p D))
    (hs : s ∈ P \ insert r (insert q (insert p D)))
    (ht : t ∈ P \ insert s (insert r (insert q (insert p D)))) :
    ∀ x ∈ ([p, q, r, s, t] : List ℕ), x ∈ P \ D := by
  have hD1 : D ⊆ insert p D := Finset.subset_insert _ _
  have hD2 := hD1.trans (Finset.subset_insert q (insert p D))
  have hD3 := hD2.trans (Finset.subset_insert r (insert q (insert p D)))
  have hD4 := hD3.trans (Finset.subset_insert s (insert r (insert q (insert p D))))
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact hp
  · exact mem_base_tail hD1 hq
  · exact mem_base_tail hD2 hr
  · exact mem_base_tail hD3 hs
  · exact mem_base_tail hD4 ht

/-- The fifth cutoff uses the same unreduced abundance products as the prefix fold. -/
theorem close_fifth_limit_eq (b c p q r s : ℕ) :
    closeFifthLimit b c p q r s =
      80 * lowerThreshold (nearPrefixProducts b c [p, q, r, s]) + 1 := rfl

/-- The grouped sixth cutoff and the relative bounds for the fifth and sixth primes. -/
theorem core45_near_sixth_exterior_cutoff_with_relative_cuts {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hCount :
      let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      ∃ u ∈ P \ (D ∪ ([p, q, r, s, t] : List ℕ).toFinset),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ t < 22 * 10 ^ 26 ∧ u < 10 ^ 29 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧
      (∀ x ∈ P \ (D ∪ ([p, q, r, s, t] : List ℕ).toFinset), u ≤ x) ∧
      lowerThreshold (nearPrefixProducts b c [p, q, r, s]) < t ∧
      t < closeFifthLimit b c p q r s ∧
      u < remainingCountCutoff 8 (nearPrefixProducts b c [p, q, r, s, t]) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let D := insert c C
  let G := T.filter (fun p => 10 ^ 45 < p)
  change T.card ≤ 18 at hCount
  have hMany : 5 ≤ G.card := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hcT : c ∈ T := close_mem_exterior h hb hc hcD
  have hcP := (Finset.mem_sdiff.mp hcT).1
  have hDP : D ⊆ P := Finset.insert_subset hcP hCoreP
  have hcSmall : c ≤ 10 ^ 45 := (close_prime_bounds hc).2.1.trans (by decide +kernel)
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList,
      hpq, hqr, hrs, hst, htRel, htHi, hpMin, _, _, _, htMin⟩ :=
    near_fifth_exterior_cases h hS hm4 he4 hb hCore hc hcD
  have htLo : lowerThreshold (nearPrefixProducts b c [p, q, r, s]) < t :=
    (Finset.mem_filter.mp htList).2.2.1
  let xs : List ℕ := [p, q, r, s, t]
  let V := xs.toFinset
  let A := D ∪ V
  have hOrder : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  have hDistinct := hOrder.imp ne_of_lt
  have hOuter : ∀ x ∈ xs, x ∈ P \ D := near_five_mem_base_tail hp hq hr hs ht
  have hVOuter : V ⊆ P \ D := fun x hx => hOuter x (List.mem_toFinset.mp hx)
  have hVCard : V.card = 5 := List.toFinset_card_of_nodup hDistinct
  have hVSmall (x : ℕ) (hx : x ∈ V) : x ≤ 10 ^ 45 := by
    have htSmall : t ≤ 10 ^ 45 := htHi.le.trans (by decide +kernel)
    have hxList := List.mem_toFinset.mp hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hxList
    rcases hxList with rfl | rfl | rfl | rfl | rfl <;> omega
  have hDisj : Disjoint D V := Finset.disjoint_left.mpr fun x hxD hxV =>
    (Finset.mem_sdiff.mp (hVOuter hxV)).2 hxD
  have hDA : D ⊆ A := Finset.subset_union_left
  have hAP : A ⊆ P := Finset.union_subset hDP (hVOuter.trans Finset.sdiff_subset)
  have hACard : A.card = D.card + 5 :=
    (Finset.card_union_of_disjoint hDisj).trans (congrArg (D.card + ·) hVCard)
  have hASmall (x : ℕ) (hx : x ∈ A \ D) : x ≤ 10 ^ 45 := by
    obtain ⟨hxA, hxD⟩ := Finset.mem_sdiff.mp hx
    exact hVSmall x ((Finset.mem_union.mp hxA).resolve_left hxD)
  have hNE : (P \ A).Nonempty := by
    obtain ⟨g, hg⟩ := Finset.card_pos.mp (by omega : 0 < G.card)
    obtain ⟨hgT, hgBig⟩ := Finset.mem_filter.mp hg
    obtain ⟨hgP, hgC⟩ := Finset.mem_sdiff.mp hgT
    have hgD : g ∉ D := fun hgD =>
      (Finset.mem_insert.mp hgD).elim (fun hgEq => hgBig.not_ge (hgEq.symm ▸ hcSmall)) hgC
    exact ⟨g, Finset.mem_sdiff.mpr ⟨hgP, fun hgA =>
      hgBig.not_ge (hASmall g (Finset.mem_sdiff.mpr ⟨hgA, hgD⟩))⟩⟩
  let u := (P \ A).min' hNE
  have hu : u ∈ P \ A := Finset.min'_mem _ hNE
  have huMin (x : ℕ) (hx : x ∈ P \ A) : u ≤ x := Finset.min'_le _ x hx
  let R := nearPrefixProducts b c xs
  let L := remainingCountCutoff 8 R
  have hThreshold : lowerThreshold R ≤ 8 * 10 ^ 27 :=
    near_exact_twelve_fifth_threshold hb hc hpList hqList hrList hsList htList
  have hLPos : 0 < L := by unfold L remainingCountCutoff; omega
  have hLHi : L < 10 ^ 29 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.add_le_add_right hThreshold 2)) 1).trans_lt
      (by decide : 8 * (8 * 10 ^ 27 + 2) + 1 < (10 : ℕ) ^ 29)
  have hGroup (hFloor : ∀ x ∈ P \ A, L ≤ x) : (∏ x ∈ P \ A, W x) ≤ W L ^ 8 :=
    near_eighteen_five_grouped_tail_cap (j := 5) hCount hMany hcT hcSmall hDA hAP hACard
      hASmall hLPos (hLHi.le.trans (by decide +kernel)) hFloor
  obtain ⟨hDen, hW⟩ := near_prefix_products_data hP hb hc hDP hDistinct hOuter
  have hm := (near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  have huCut : u < L :=
    minimum_lt_grouped_count_cutoff hP E hm he hAP (by decide) (by decide)
      hu huMin hDen hW (hThreshold.trans (by decide)) hGroup
  have huSmall : u < 10 ^ 29 := huCut.trans hLHi
  have hPrefixInA {x : ℕ} (hx : x ∈ xs) : x ∈ A :=
    Finset.mem_union_right D (List.mem_toFinset.mpr hx)
  have hBeforeT : insert s (insert r (insert q (insert p D))) ⊆ A :=
    Finset.insert_subset (hPrefixInA (by simp [xs]))
      (Finset.insert_subset (hPrefixInA (by simp [xs]))
        (Finset.insert_subset (hPrefixInA (by simp [xs]))
          (Finset.insert_subset (hPrefixInA (by simp [xs])) hDA)))
  have htuLe := htMin u (mem_base_tail hBeforeT hu)
  have htuNe : t ≠ u := fun heq =>
    (Finset.mem_sdiff.mp hu).2 (heq ▸ hPrefixInA (by simp [xs] : t ∈ xs))
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, lt_of_le_of_ne htuLe htuNe, htHi, huSmall, hpMin, huMin, htLo, htRel, huCut⟩

/-- The grouped sixth cutoff together with the first exterior's minimality. -/
theorem core45_near_sixth_exterior_cutoff_with_first_min {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hCount :
      let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      ∃ u ∈ P \ (D ∪ ([p, q, r, s, t] : List ℕ).toFinset),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ t < 22 * 10 ^ 26 ∧ u < 10 ^ 29 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧
      ∀ x ∈ P \ (D ∪ ([p, q, r, s, t] : List ℕ).toFinset), u ≤ x := by
  dsimp only
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, htu, htHi, huHi, hpMin, huMin, _, _, _⟩ :=
    core45_near_sixth_exterior_cutoff_with_relative_cuts h hS hm4 he4 hb hCore hc hcD hCount
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, htu, htHi, huHi, hpMin, huMin⟩

/-- The sixth prime after the close prime satisfies the grouped cutoff. -/
theorem core45_near_sixth_exterior_cutoff {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hCount :
      let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      ∃ u ∈ P \ (D ∪ ([p, q, r, s, t] : List ℕ).toFinset),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ t < 22 * 10 ^ 26 ∧ u < 10 ^ 29 ∧
      ∀ x ∈ P \ (D ∪ ([p, q, r, s, t] : List ℕ).toFinset), u ≤ x := by
  dsimp only
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, htu, htHi, huHi, _, huMin⟩ :=
    core45_near_sixth_exterior_cutoff_with_first_min h hS hm4 he4 hb hCore hc hcD hCount
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, htu, htHi, huHi, huMin⟩

/-- The close prime and the six least remaining exteriors bound the
product of all small exteriors in the eighteen-exterior window. -/
theorem core45_near_small_exterior_product_le_442 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hCount :
      let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    (∏ p ∈ T.filter (fun p => p ≤ 10 ^ 45), p) ≤ 10 ^ 442 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let D := insert c C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  change (∏ p ∈ S, p) ≤ 10 ^ 442
  change T.card ≤ 18 at hCount
  have hMany : 5 ≤ G.card := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSCount : S.card ≤ 13 := by omega
  have hcT : c ∈ T := close_mem_exterior h hb hc hcD
  have hcHi : c ≤ 41 * 10 ^ 18 := (close_prime_bounds hc).2.1.trans (by decide +kernel)
  have hcSmall : c ≤ 10 ^ 45 := hcHi.trans (by decide +kernel)
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, _,
      hpq, hqr, hrs, hst, _, htHi, huSmall, _⟩ :=
    core45_near_sixth_exterior_cutoff h hS hm4 he4 hb hCore hc hcD hCount
  let xs : List ℕ := [p, q, r, s, t]
  let V := xs.toFinset
  let A := D ∪ V
  have hOrder : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  have hDistinct := hOrder.imp ne_of_lt
  have hOuter : ∀ x ∈ xs, x ∈ P \ D := near_five_mem_base_tail hp hq hr hs ht
  have hVOuter : V ⊆ P \ D := fun x hx => hOuter x (List.mem_toFinset.mp hx)
  have hVCard : V.card = 5 := List.toFinset_card_of_nodup hDistinct
  have hVSmall (x : ℕ) (hx : x ∈ V) : x ≤ 10 ^ 45 := by
    have htSmall : t ≤ 10 ^ 45 := htHi.le.trans (by decide +kernel)
    have hxList := List.mem_toFinset.mp hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hxList
    rcases hxList with rfl | rfl | rfl | rfl | rfl <;> omega
  have hDA : D ⊆ A := Finset.subset_union_left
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
  let U := insert c V
  have hcOut : c ∉ V := fun hcV => (Finset.mem_sdiff.mp (hVOuter hcV)).2 (Finset.mem_insert_self _ _)
  have hUCard : U.card = 6 := by
    rw [show U = insert c V from rfl, Finset.card_insert_of_notMem hcOut, hVCard]
  have hUProd : (∏ x ∈ U, x) ≤ 10 ^ 143 := by
    dsimp only [U, V]
    rw [Finset.prod_insert hcOut, List.prod_toFinset _ hDistinct]
    simp only [xs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc
      _ ≤ (41 * 10 ^ 18) * (3011361496229313396223 * ((531 * 10 ^ 21) *
          ((302 * 10 ^ 22) * ((94 * 10 ^ 24) * (22 * 10 ^ 26))))) :=
        Nat.mul_le_mul hcHi (Nat.mul_le_mul hpHi (Nat.mul_le_mul hqHi.le
          (Nat.mul_le_mul hrHi.le (Nat.mul_le_mul hsHi.le htHi.le))))
      _ ≤ _ := by decide +kernel
  have hUS : U ⊆ S := Finset.insert_subset (Finset.mem_filter.mpr ⟨hcT, hcSmall⟩)
    (fun x hx => Finset.mem_filter.mpr
      ⟨mem_base_tail (Finset.subset_insert c C) (hVOuter hx), hVSmall x hx⟩)
  have hUA : U ⊆ A := Finset.insert_subset (hDA (Finset.mem_insert_self _ _)) Finset.subset_union_right
  have huOut : u ∉ U := fun huU => (Finset.mem_sdiff.mp hu).2 (hUA huU)
  have huT : u ∈ T := mem_base_tail ((Finset.subset_insert c C).trans hDA) hu
  let U₇ := insert u U
  have hU₇S : U₇ ⊆ S := Finset.insert_subset
    (Finset.mem_filter.mpr ⟨huT, huSmall.le.trans (by decide +kernel)⟩) hUS
  have hU₇Card : U₇.card = 7 := by
    rw [show U₇ = insert u U from rfl, Finset.card_insert_of_notMem huOut, hUCard]
  have hU₇Prod : (∏ x ∈ U₇, x) ≤ 10 ^ 172 := by
    rw [show U₇ = insert u U from rfl, Finset.prod_insert huOut]
    exact (Nat.mul_le_mul huSmall.le hUProd).trans (by decide +kernel)
  have hRestCount : (S \ U₇).card ≤ 6 := by
    rw [Finset.card_sdiff_of_subset hU₇S, hU₇Card]
    omega
  have hRestProd : (∏ x ∈ S \ U₇, x) ≤ (10 ^ 45) ^ 6 := by
    apply (Finset.prod_le_pow_card (S \ U₇) id (10 ^ 45) ?_).trans
      (Nat.pow_le_pow_right (by decide +kernel) hRestCount)
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  rw [← Finset.prod_sdiff hU₇S]
  exact (Nat.mul_le_mul hRestProd hU₇Prod).trans (by decide +kernel)

#print axioms core45_near_sixth_exterior_cutoff
#print axioms core45_near_small_exterior_product_le_442

end OMA.Erdos1052Z11NearSevenSmallExteriorProduct
