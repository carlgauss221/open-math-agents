import Erdos1052Z11EighthSupplyingCases
import Erdos1052Z11TenEighthCandidates
import Erdos1052Z11TenBinaryResidual
import Erdos1052Z11ExactEightExteriorCuts
import Erdos1052Z11ExcludeExactSixExterior
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExactTenExteriorCuts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthSourceSieve (earlierCandidates)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthCoreSieve (sixthCoreFloor)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhSourceSieve (seventhSourcePairs)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreFloor seventhCoreCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11EighthSourceSieve (eighthEarlierCandidates eighthSourcePairs)
open OMA.Erdos1052Z11EighthSupplyingCases (far_eighth_supplying_cases)
open OMA.Erdos1052Z11TenEighthCandidates
  (tenEighthCandidates ten_eighth_candidates_of_support ten_eighth_candidate_subset)
open OMA.Erdos1052Z11TenBinaryResidual (tenSeedAllowed tenSeedProduct ten_last_ge_of_seed_dvd)
open OMA.Erdos1052Z11BinarySeedDvd (binary_seed_dvd_simple_product)
open OMA.Erdos1052Z11FifthExteriorAfterCore45 (four_prefix_weighted_gap)
open OMA.Erdos1052Z11SixthExteriorAfterCore45 (five_prefix_weighted_gap)
open OMA.Erdos1052Z11SeventhExteriorAfterCore45 (six_prefix_weighted_gap)
open OMA.Erdos1052Z11EighthExteriorAfterCore45 (seven_prefix_weighted_gap)
open OMA.Erdos1052Z11SixExteriorBinaryData (core_binary_sum)
open OMA.Erdos1052Z11LargestSimplePrime (largest_simple_prime_of_balance)
open OMA.Erdos1052Z11ExactBalanceValuations (exact_of_balance)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExcludeExactSixExterior (eight_exterior_primes)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private finite_tail_min_lt from Erdos1052Z11ExactEightExteriorCuts

set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

private theorem val_add_one_le_of_lt {v L k : ℕ} (hv : v < L) (hBound : L < 2 ^ (k + 1)) :
    padicValNat 2 (v + 1) ≤ k := by
  by_contra! h
  have hPow : (2 : ℕ) ^ (k + 1) ≤ 2 ^ padicValNat 2 (v + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt h)
  have hd : (2 : ℕ) ^ padicValNat 2 (v + 1) ∣ v + 1 := pow_padicValNat_dvd
  exact (not_le_of_gt hBound) (hPow.trans ((Nat.le_of_dvd (Nat.succ_pos v) hd).trans (Nat.succ_le_of_lt hv)))

/-- With exactly ten exterior primes, the fifth through eighth minima lie in
shorter windows, followed by two ordered primes with the given binary valuation. -/
theorem exact_ten_exterior_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (P \ C).card = 10 →
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)), ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p C)))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))),
      ∃ w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))), ∃ y z : ℕ,
      P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))) = {y, z} ∧
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ v ∈ seventhCandidates b ∧ w ∈ tenEighthCandidates b ∧
      fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧ seventhCoreFloor b ≤ u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y ∧ y < z ∧ z % 4 = 1 ∧
      t < 100000000000000000000000 ∧ u < 1700000000000000000000000 ∧
      v < 90000000000000000000000000 ∧ w < 600000000000000000000000000 ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p C)))), u ≤ x) ∧
      (∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))), v ≤ x) ∧
      (∀ x ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))), w ≤ x) ∧
      (w ∈ seventhCoreCandidates b ∨ ∃ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), (d, w) ∈ eighthSourcePairs b) ∧
      390 ≤ padicValNat 2 n ∧
      padicValNat 2 n = 380 + padicValNat 2 (p + 1) + padicValNat 2 (q + 1) + padicValNat 2 (r + 1) +
        padicValNat 2 (s + 1) + padicValNat 2 (t + 1) + padicValNat 2 (u + 1) + padicValNat 2 (v + 1) +
        padicValNat 2 (w + 1) + padicValNat 2 (y + 1) ∧
      (y < 50000000000000000000000000000 → padicValNat 2 n ≤ 1085 ∧ (10 : ℕ) ^ 70 ≤ z) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  change (P \ C).card = 10 → _
  intro hTen
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, hPair, hrList, hsList, htList, huList,
    hvList, hsFloor, htFloor, huFloor, hpq, hqr, hrs, hst, htu, huv, hvw, _, _, _, hFirst,
    hSecond, hThird, hFourth, hFifth, hSixth, hSeventh, hEighth, _, _, _, _, _, _, _, _, hvSource,
    _, _, hvCoreList, _, hwSource, _, hwCore⟩ :=
    far_eighth_supplying_cases h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨htP, htOut⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨huP, huOut⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hwP, hwOut⟩ := Finset.mem_sdiff.mp hw
  let D4 := insert s (insert r (insert q (insert p C)))
  let D5 := insert t D4
  let D6 := insert u D5
  let D7 := insert v D6
  let D8 := insert w D7
  have hD4P : D4 ⊆ P :=
    Finset.insert_subset hsP (Finset.insert_subset hrP (Finset.insert_subset hqP (Finset.insert_subset hpP hCoreP)))
  have hD5P : D5 ⊆ P := Finset.insert_subset htP hD4P
  have hD6P : D6 ⊆ P := Finset.insert_subset huP hD5P
  have hD7P : D7 ⊆ P := Finset.insert_subset hvP hD6P
  have hD8P : D8 ⊆ P := Finset.insert_subset hwP hD7P
  have hD4card : D4.card = C.card + 4 := by
    dsimp only [D4]
    rw [Finset.card_insert_of_notMem hsOut, Finset.card_insert_of_notMem hrOut,
      Finset.card_insert_of_notMem hqOut, Finset.card_insert_of_notMem hpOut]
  have hD5card : D5.card = C.card + 5 := by
    change (insert t D4).card = _
    rw [Finset.card_insert_of_notMem (show t ∉ D4 from htOut), hD4card]
  have hD6card : D6.card = C.card + 6 := by
    change (insert u D5).card = _
    rw [Finset.card_insert_of_notMem (show u ∉ D5 from huOut), hD5card]
  have hD7card : D7.card = C.card + 7 := by
    change (insert v D6).card = _
    rw [Finset.card_insert_of_notMem (show v ∉ D6 from hvOut), hD6card]
  have hD8card : D8.card = C.card + 8 := by
    change (insert w D7).card = _
    rw [Finset.card_insert_of_notMem (show w ∉ D7 from hwOut), hD7card]
  have hPcard : C.card + 10 = P.card := by
    have hSplit := Finset.card_sdiff_add_card_eq_card hCoreP
    change (P \ C).card + C.card = P.card at hSplit
    omega
  have hTailCard {D : Finset ℕ} {k : ℕ} (hDP : D ⊆ P) (hDcard : D.card = C.card + k) :
      (P \ D).card + k = 10 := by
    have hSplit := Finset.card_sdiff_add_card_eq_card hDP
    omega
  have hTail4 : (P \ D4).card = 6 := by have := hTailCard hD4P hD4card; omega
  have hTail5 : (P \ D5).card = 5 := by have := hTailCard hD5P hD5card; omega
  have hTail6 : (P \ D6).card = 4 := by have := hTailCard hD6P hD6card; omega
  have hTail7 : (P \ D7).card = 3 := by have := hTailCard hD7P hD7card; omega
  have hTail8 : (P \ D8).card = 2 := by have := hTailCard hD8P hD8card; omega
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCoreP
  have hAbundance := abundance_eq_of_balance hP E
  have hGap4 := four_prefix_weighted_gap hP E hb hCoreP hp hq hr hs hPair hrList hsList hpq hqr hrs
  have hGap5 := five_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hPair hrList hsList htList hsFloor hpq hqr hrs hst
  have hGap6 := six_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hu hPair hrList hsList htList huList
    hsFloor hpq hqr hrs hst htu
  have hvEligible : v ∈ seventhCoreCandidates b ∨
      ∃ d ∈ ({p, q, r, s, t, u} : Finset ℕ), (d, v) ∈ seventhSourcePairs b := by
    by_cases hSup : ∃ d ∈ ({p, q, r, s, t, u} : Finset ℕ), d ∣ v + 1
    · obtain ⟨d, hd, hDiv⟩ := hSup
      exact Or.inr ⟨d, hd, (hvSource d hd hDiv).1⟩
    · exact Or.inl (hvCoreList fun d hd hDiv => hSup ⟨d, hd, hDiv⟩)
  have hGap7 := seven_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hu hv hPair hrList hsList
    htList huList hvList hsFloor hpq hqr hrs hst htu huv hvEligible
  have htHi : t < 100000000000000000000000 :=
    finite_tail_min_lt hm he hD4P hTail4 hFifth hGap4 hAbundance (by decide) (by decide +kernel) (by decide +kernel)
  have huHi : u < 1700000000000000000000000 :=
    finite_tail_min_lt hm he hD5P hTail5 hSixth hGap5 hAbundance (by decide) (by decide +kernel) (by decide +kernel)
  have hvHi : v < 90000000000000000000000000 :=
    finite_tail_min_lt hm he hD6P hTail6 hSeventh hGap6 hAbundance (by decide) (by decide +kernel) (by decide +kernel)
  have hwHi : w < 600000000000000000000000000 :=
    finite_tail_min_lt hm he hD7P hTail7 hEighth hGap7 hAbundance (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨hwList, hwEligible⟩ :=
    ten_eighth_candidates_of_support hP E hm4 he4 hb hCoreP hwP hwOut hvList huFloor huv hvw hwHi hwCore
      (fun d hd hdDiv => (hwSource d hd hdDiv).1)
  have hOrderedTail : ∃ y z : ℕ, y < z ∧ P \ D8 = {y, z} := by
    obtain ⟨y, z, hNe, hTail⟩ := Finset.card_eq_two.mp hTail8
    rcases lt_or_gt_of_ne hNe with hLT | hGT
    · exact ⟨y, z, hLT, hTail⟩
    · exact ⟨z, y, hGT, hTail.trans (Finset.pair_comm y z)⟩
  obtain ⟨y, z, hyz, hTail⟩ := hOrderedTail
  have hy : y ∈ P \ D8 := hTail ▸ Finset.mem_insert_self y {z}
  have hz : z ∈ P \ D8 := hTail ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
  obtain ⟨hyP, hyOut⟩ := Finset.mem_sdiff.mp hy
  have hwy : w < y := by
    refine lt_of_le_of_ne (hEighth y (Finset.mem_sdiff.mpr ⟨hyP, ?_⟩)) ?_
    · intro hMem
      exact hyOut (Finset.mem_insert_of_mem hMem)
    · intro hEq
      exact hyOut (Finset.mem_insert.mpr (Or.inl hEq.symm))
  have hCoreLt : ∀ b ∈ partners, ∀ x ∈ coreWith2179742219647188991 b, x < fifthCoreFloor b := by
    decide +kernel
  have hZMax (x : ℕ) (hx : x ∈ P) : x ≤ z := by
    by_cases hxD : x ∈ D8
    · simp only [D8, D7, D6, D5, D4, Finset.mem_insert] at hxD
      rcases hxD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hC
      all_goals try omega
      have hxS := (hCoreLt b hb x hC).trans_le hsFloor
      omega
    · have hxTail := Finset.mem_sdiff.mpr ⟨hx, hxD⟩
      rw [hTail] at hxTail
      rcases Finset.mem_insert.mp hxTail with hxY | hxZ
      · exact hxY ▸ hyz.le
      · exact (Finset.mem_singleton.mp hxZ) ▸ le_rfl
  obtain ⟨hz4, hzVal⟩ := largest_simple_prime_of_balance hP E hm4 he4 (Finset.mem_sdiff.mp hz).1 hZMax
  let val (x : ℕ) := padicValNat 2 (x + 1)
  have hValProd : (∏ x ∈ P, (x + 1)).factorization 2 = ∑ x ∈ P, val x := by
    simpa only [val, Nat.factorization_def _ Nat.prime_two] using
      (show (∏ x ∈ P, (x + 1)).factorization 2 = ∑ x ∈ P, (x + 1).factorization 2 from
        Nat.factorization_prod_apply (fun x _ => Nat.succ_ne_zero x))
  have hValSplit : (∑ x ∈ P, val x) =
      (∑ x ∈ C, val x) + val p + val q + val r + val s + val t + val u + val v + val w + val y + val z := by
    rw [← Finset.sum_sdiff hD8P, hTail, Finset.sum_insert (show y ∉ ({z} : Finset ℕ) by simpa using hyz.ne),
      Finset.sum_singleton]
    dsimp only [D8, D7, D6, D5, D4]
    rw [Finset.sum_insert hwOut, Finset.sum_insert hvOut, Finset.sum_insert huOut, Finset.sum_insert htOut,
      Finset.sum_insert hsOut, Finset.sum_insert hrOut, Finset.sum_insert hqOut, Finset.sum_insert hpOut]
    ac_rfl
  have hValEq := (exact_of_balance hP E hm4 he4).1
  change (∏ x ∈ P, (x + 1)).factorization 2 = padicValNat 2 n at hValEq
  rw [hValProd, hValSplit, (show (∑ x ∈ C, val x) = 379 from core_binary_sum hb)] at hValEq
  change val z = 1 at hzVal
  have hmEq : padicValNat 2 n = 380 + val p + val q + val r + val s + val t + val u + val v + val w + val y := by
    omega
  have hmLo := (eight_exterior_primes h hS hm4 he4 hb hCore hAbsent).2
  have hmBound (hyHi : y < 50000000000000000000000000000) : padicValNat 2 n ≤ 1085 := by
    have hpqHi := (Finset.mem_filter.mp hPair).2
    have hsHi := (Finset.mem_filter.mp hsList).2.2
    have hpVal : val p ≤ 69 := val_add_one_le_of_lt hpqHi.1 (by decide)
    have hqVal : val q ≤ 69 := val_add_one_le_of_lt hpqHi.2 (by decide)
    have hrVal : val r ≤ 71 := val_add_one_le_of_lt (hrs.trans hsHi) (by decide)
    have hsVal : val s ≤ 71 := val_add_one_le_of_lt hsHi (by decide)
    have htVal : val t ≤ 76 := val_add_one_le_of_lt htHi (by decide)
    have huVal : val u ≤ 80 := val_add_one_le_of_lt huHi (by decide)
    have hvVal : val v ≤ 86 := val_add_one_le_of_lt hvHi (by decide)
    have hwVal : val w ≤ 88 := val_add_one_le_of_lt hwHi (by decide)
    have hyVal : val y ≤ 95 := val_add_one_le_of_lt hyHi (by decide)
    omega
  have hLast (hyHi : y < 50000000000000000000000000000) : (10 : ℕ) ^ 70 ≤ z := by
    obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
    obtain ⟨hFirstLists, _⟩ := Finset.mem_filter.mp hIndependent
    obtain ⟨hpFar, hqCandidates⟩ := Finset.mem_product.mp hFirstLists
    obtain ⟨_, hqFar⟩ := second_data hb hqCandidates hqHi
    obtain ⟨hsCandidates, _, hsHi⟩ := Finset.mem_filter.mp hsList
    have hEarlierSubset : ((earlierCandidates b ∪ fifthCandidates b) ∪ sixthCandidates b) ∪ seventhCandidates b ⊆
        tenSeedAllowed b := fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_right _ (show x ∈ eighthEarlierCandidates b from hx))
    have hAllowed {x : ℕ} (hx : x ∈ D8) : x ∈ tenSeedAllowed b := by
      simp only [D8, D7, D6, D5, D4, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hC
      · rcases Finset.mem_union.mp (ten_eighth_candidate_subset hb hwList) with hEarlier | hNew
        · exact hEarlierSubset hEarlier
        · exact Finset.mem_union_right _ hNew
      · exact hEarlierSubset (Finset.mem_union_right _ hvList)
      · exact hEarlierSubset (Finset.mem_union_left _ (Finset.mem_union_right _ huList))
      · exact hEarlierSubset (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ htList)))
      · exact hEarlierSubset (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsCandidates, hsHi⟩)))))
      · exact hEarlierSubset (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrList, hrs.trans hsHi⟩)))))
      · exact hEarlierSubset (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ hqFar))))
      · exact hEarlierSubset (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ hpFar))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hC)
    have hProdDvd : (∏ x ∈ D8, x) ∣ tenSeedProduct b :=
      Finset.prod_dvd_prod_of_subset _ _ id (fun _ hx => hAllowed hx)
    have hProdSplit : (∏ x ∈ D8, x) * (y * z) = ∏ x ∈ P, x := by
      rw [← Finset.prod_sdiff hD8P, hTail,
        Finset.prod_insert (show y ∉ ({z} : Finset ℕ) by simpa using hyz.ne),
        Finset.prod_singleton, mul_comm (y * z)]
    have hSeedDvd := binary_seed_dvd_simple_product E hm4
    rw [← hProdSplit] at hSeedDvd
    have hYZ : 0 < y * z := Nat.mul_pos (hP y hyP).1.pos (hP z (Finset.mem_sdiff.mp hz).1).1.pos
    exact ten_last_ge_of_seed_dvd hb hmLo (hmBound hyHi) hm4 hyHi hYZ
      (hSeedDvd.trans (mul_dvd_mul hProdDvd (dvd_refl (y * z))))
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, z, hTail, hPair, hrList, hsList,
    htList, huList, hvList, hwList, hsFloor, htFloor, huFloor, hpq, hqr, hrs, hst, htu, huv, hvw, hwy,
    hyz, hz4, htHi, huHi, hvHi, hwHi, hFirst, hSecond, hThird, hFourth, hFifth, hSixth, hSeventh,
    hEighth, hwEligible, hmLo, hmEq, fun hyHi => ⟨hmBound hyHi, hLast hyHi⟩⟩

end OMA.Erdos1052Z11ExactTenExteriorCuts
