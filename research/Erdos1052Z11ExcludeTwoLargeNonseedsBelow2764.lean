import Erdos1052Z11SixLargeElevenCasesBelow2764
import Erdos1052Z11BinaryCasesThrough2558
import Erdos1052Z11SmallSeedCountsThrough2558
import Erdos1052Z11FarPrefixSeedsBelow2764
import Erdos1052Z11NearPrefixSeedsBelow2764
import Erdos1052Z11FarCoreSeedShapeBelow2764
import Erdos1052Z11FarOneSeedShapeBelow2764
import Erdos1052Z11FarTwoSeedShapeBelow2764
import Erdos1052Z11NearCoreSeedShapeBelow2764
import Erdos1052Z11NearOneSeedShapeBelow2764
import Erdos1052Z11NearTwoSeedShapeBelow2764
import Erdos1052Z11ExcludeSingleLargeNonseedAt2362
import Erdos1052Z11SixLargeCasesBelow2764
import Erdos1052Z11ExcludeSixLargeThrough1726
import Erdos1052Z11Core45ExteriorParity
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExcludeFiveLargeAtEighteen (core45_six_large_at_eighteen)
open OMA.Erdos1052Z11SixLargeElevenCasesBelow2764 (core45_eleven_cases_below_2764_at_six_large)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open OMA.Erdos1052Z11BinaryCasesThrough2558
  (core45_binary_half_mem_through_2558_at_six_large binary_half_prime_odd_through_2558)
open OMA.Erdos1052Z11SmallSeedCountsThrough2558
  (core45_at_least_two_small_seed_primes_through_2558
    core45_small_seed_count_ge_large_nonseed_count_through_2558)
open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedIndicesBelow2764)
open OMA.Erdos1052Z11ExcludeSixLargeThrough1726 (small_seed_count_le_remaining_places)
open OMA.Erdos1052Z11Core45ExteriorParity (core45_even_exterior_card)
open private small_prime_lt_cut mul_le_cut_of_successor from Erdos1052Z11ExcludeSixLargeThrough1726
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_726)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearPrefixSeedsBelow2764
  (near_prefix_prime_not_dvd_eleven_below_2764 near_prefix_prime_not_dvd_binary_below_2764)
open OMA.Erdos1052Z11FarPrefixSeedsBelow2764
  (far_prefix_prime_not_dvd_eleven_below_2764 far_prefix_prime_not_dvd_binary_below_2764)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_sixth_exterior_cutoff_with_first_min)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11FarSmallBinarySuccessorShapes
  (small_binary_successor_shape_for_cover_of_factors far_small_binary_successor_shape_of_factors)
open OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers (far_small_binary_core_multiplier_mem)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11FarCoreSeedShapeBelow2764 (far_core_seed_shape_not_dvd_below_2764)
open OMA.Erdos1052Z11FarOneSeedShapeBelow2764 (far_one_seed_shape_not_dvd_below_2764)
open OMA.Erdos1052Z11FarTwoSeedShapeBelow2764 (far_two_seed_shape_not_dvd_below_2764)
open OMA.Erdos1052Z11NearCoreSeedShapeBelow2764 (near_core_seed_shape_not_dvd_below_2764)
open OMA.Erdos1052Z11NearOneSeedShapeBelow2764 (near_one_seed_shape_not_dvd_below_2764)
open OMA.Erdos1052Z11NearTwoSeedShapeBelow2764 (near_two_seed_shape_not_dvd_below_2764)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private close_mem_exterior from Erdos1052Z11NearSevenSmallExteriorProduct
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45


set_option maxRecDepth 19000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 3000

private theorem binary_seed_index_mem {s : ℕ} (hs : s ∈ binaryHalvesThrough2558) :
    (2, s) ∈ seedIndicesBelow2764 := by
  have hCheck : binaryHalvesThrough2558.all (fun s => decide ((2, s) ∈ seedIndicesBelow2764)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hCheck s hs)

private theorem seed_divisor_order {m e x : ℕ} (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hxPrime : x.Prime) (hxLo : 122 < x)
    (hs : m / 2 ∈ binaryHalvesThrough2558)
    (heCases : e = 2362 ∨ e = 2446 ∨ e = 2458 ∨ e = 2558)
    (hxSeed : x ∣ (2 ^ m + 1) / 5 ∨ x ∣ (1 + 11 ^ e) / 122) :
    ∃ a t : ℕ, (a, t) ∈ seedIndicesBelow2764 ∧
      4 * t ∣ x - 1 ∧ x ∣ a ^ (2 * t) + 1 := by
  rcases hxSeed with hxX | hxY
  · obtain ⟨hPrime, hOdd⟩ := binary_half_prime_odd_through_2558 hs
    have hmEq : 2 * (m / 2) = m := by omega
    have hRaw : x ∣ 2 ^ (2 * (m / 2)) + 1 :=
      hmEq.symm ▸ (binary_normalized_dvd_iff hm4 hxPrime (by omega)).1 hxX
    exact ⟨2, m / 2, binary_seed_index_mem hs, four_mul_index_dvd_prime_sub_one_of_binary_seed
      hxPrime (by omega) hPrime hOdd hRaw, hRaw⟩
  · have ht : e / 2 = 1181 ∨ e / 2 = 1223 ∨ e / 2 = 1229 ∨ e / 2 = 1279 := by omega
    have hIndex : (11, e / 2) ∈ seedIndicesBelow2764 ∧ (e / 2).Prime ∧ Odd (e / 2) := by
      rcases ht with ht | ht | ht | ht <;> rw [ht] <;> decide +kernel
    obtain ⟨hIdx, hPrime, hOdd⟩ := hIndex
    have heEq : 2 * (e / 2) = e := by omega
    have hRaw : x ∣ 1 + 11 ^ (2 * (e / 2)) :=
      heEq.symm ▸ (eleven_normalized_dvd_iff he4 hxPrime hxLo).1 hxY
    exact ⟨11, e / 2, hIdx, four_mul_index_dvd_prime_sub_one_of_eleven_seed
      hxPrime (by omega) hPrime hOdd hRaw, by simpa only [Nat.add_comm] using hRaw⟩

/-- The ranked prefix requires at least nine places in addition to the
small seed primes and their distinct suppliers. -/
theorem core45_small_seed_places_below_2764 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 2764) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 18 → G.card ≤ 6 → 9 + 2 * K.card ≤ S.card := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  change T.card ≤ 18 → G.card ≤ 6 → 9 + 2 * K.card ≤ S.card
  intro hCount hG
  have hmEq : 2 * (m / 2) = m := by change m % 4 = 2 at hm4; omega
  have heCases : e = 2362 ∨ e = 2446 ∨ e = 2458 ∨ e = 2558 :=
    core45_eleven_cases_below_2764_at_six_large h hS hm4 he4 hb hCore heHi hCount hG
  have heBound : e ≤ 2558 := by omega
  have hs := core45_binary_half_mem_through_2558_at_six_large
    h hS hm4 he4 hb hCore heBound hCount hG
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rcases heCases with hEq | hEq | hEq | hEq <;> rw [hEq] <;> decide +kernel
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hP11 : 11 ∉ P := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 11)
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime := (hP p (Finset.mem_sdiff.mp (hST hp)).1).1
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcDvd⟩ := hClose
    obtain ⟨U, hUS, hUCard, _, hCat⟩ :=
      core45_near_ten_small_prefix_weight_le_726 h hS hm4 he4 hb hCore hc hcDvd hCount
    change U ⊆ S at hUS
    have hUNo (p : ℕ) (hp : p ∈ U) : (¬ p ∣ X) ∧ (¬ p ∣ Y) := by
      refine ⟨?_, near_prefix_prime_not_dvd_eleven_below_2764 (hCat p hp) heCases⟩
      dsimp only [X]
      rw [← hmEq]
      exact near_prefix_prime_not_dvd_binary_below_2764 (hCat p hp) hs (hPrime p (hUS hp))
    have hTail := small_seed_count_le_remaining_places hP hP11 E h5 h122 hUNo (by
      intro x hx hFactors hxSeed
      have hxS := (Finset.mem_sdiff.mp hx).1
      have hxU := (Finset.mem_sdiff.mp hx).2
      obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp (hST hxS)
      have hxNe : x ≠ c := by
        intro hxEq
        subst x
        rcases hxSeed with hxX | hxY
        · apply near_prefix_prime_not_dvd_binary_below_2764 (Or.inl hc) hs (hPrime c hxS)
          exact hmEq.symm ▸ hxX
        · exact near_prefix_prime_not_dvd_eleven_below_2764 (Or.inl hc) heCases hxY
      let D := insert c C
      let V := U.erase c
      have hcP : c ∈ P := (Finset.mem_sdiff.mp (close_mem_exterior h hb hc hcDvd)).1
      have hDP : D ⊆ P := Finset.insert_subset hcP hCP
      have hV (p : ℕ) (hp : p ∈ V) : p ∈ P \ D := by
        obtain ⟨hpNe, hpU⟩ := Finset.mem_erase.mp hp
        obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hST (hUS hpU))
        exact Finset.mem_sdiff.mpr ⟨hpP, fun hpD => (Finset.mem_insert.mp hpD).elim hpNe hpC⟩
      have hxD : x ∈ P \ D :=
        Finset.mem_sdiff.mpr ⟨hxP, fun hxD => (Finset.mem_insert.mp hxD).elim hxNe hxC⟩
      have hxOut : x ∈ P \ (D ∪ V) := Finset.mem_sdiff.mpr ⟨hxP,
        fun hxIn => (Finset.mem_union.mp hxIn).elim (Finset.mem_sdiff.mp hxD).2
          (fun hxV => hxU (Finset.mem_of_mem_erase hxV))⟩
      obtain ⟨p, _, _, _, _, _, _, _, _, _, _, _, hpList, _, _, _, _,
        _, _, _, _, _, _, _, hpMin, _⟩ :=
        core45_near_sixth_exterior_cutoff_with_first_min h hS hm4 he4 hb hCore hc hcDvd hCount
      have hFloor (q : ℕ) (hq : q ∈ P \ D) : 58922351164924629223 ≤ q :=
        (near_first_candidate_floor (p := p) hb hc hpList).trans (hpMin q hq)
      have hVCat (q : ℕ) (hq : q ∈ V) : q ∈ nearNinePrimeList := by
        refine (hCat q (Finset.mem_of_mem_erase hq)).resolve_left fun hqClose => ?_
        have hQSmall : q < 58922351164924629223 := by
          fin_cases hqClose <;> decide +kernel
        exact hQSmall.not_ge (hFloor q (hV q hq))
      have hxFloor := hFloor x hxD
      have hxHi := small_prime_lt_cut (hP x hxP).1 (hP x hxP).2 (Finset.mem_filter.mp hxS).2
      have hxSucc := Nat.succ_le_of_lt hxHi
      obtain ⟨a, t, hIdx, hxOrder, hxRaw⟩ :=
        seed_divisor_order hm4 he4 (hP x hxP).1 (by omega) hs heCases hxSeed
      have hFour := (dvd_mul_right 4 t).trans hxOrder
      have hFactorsD (r : ℕ) (hr : r.Prime) (hrTwo : r ≠ 2) (hr11 : r ≠ 11)
          (hrDvd : r ∣ x + 1) : r ∈ D ∪ V := by
        rcases Finset.mem_union.mp (hFactors r hr hrTwo hr11 hrDvd) with hrC | hrU
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hrC)
        · rcases eq_or_ne r c with rfl | hrNe
          · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hrNe, hrU⟩)
      obtain ⟨_, hAvailable, hNo11, hCover, hCoreFloor⟩ := available_factors_data hb hc
      rcases small_binary_successor_shape_for_cover_of_factors hP E hm4 he4 hDP
          hAvailable hNo11 hCover hCoreFloor hV (fun q hq => hFloor q (hV q hq))
          hxOut hFactorsD hxSucc hFour with hOnly | hOne | hPair
      · obtain ⟨j, F, hj, hF, hCard, hEq⟩ := hOnly
        exact near_core_seed_shape_not_dvd_below_2764 hb hc hIdx hF hCard hj hxFloor hxHi
          hxOrder (by omega) hxRaw
      · obtain ⟨d, hd, j, F, hj, hF, hCard, hEq⟩ := hOne
        rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
        exact near_one_seed_shape_not_dvd_below_2764 hb hc hIdx (hVCat d hd)
          hF hCard hj (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw
      · obtain ⟨d, hd, f, hf, hNe, j, hj, hEq⟩ := hPair
        rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
        exact near_two_seed_shape_not_dvd_below_2764 hIdx (hVCat d hd) (hVCat f hf) hNe hj
          (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw)
    change 2 * K.card ≤ (S \ U).card at hTail
    rw [Finset.card_sdiff_of_subset hUS, hUCard] at hTail
    have hSize := Finset.card_le_card hUS
    omega
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c, hc, hcD⟩
    obtain ⟨U, hUS, hUCard, _, hCat⟩ :=
      core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore hAbsent
    change U ⊆ S at hUS
    have hUNo (p : ℕ) (hp : p ∈ U) : (¬ p ∣ X) ∧ (¬ p ∣ Y) := by
      refine ⟨?_, far_prefix_prime_not_dvd_eleven_below_2764 (hCat p hp) heCases⟩
      dsimp only [X]
      rw [← hmEq]
      exact far_prefix_prime_not_dvd_binary_below_2764 (hCat p hp) hs (hPrime p (hUS hp))
    have hTail := small_seed_count_le_remaining_places hP hP11 E h5 h122 hUNo (by
      intro x hx hFactors hxSeed
      have hxS := (Finset.mem_sdiff.mp hx).1
      have hxT := hST hxS
      obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
      have hxOut : x ∈ P \ (C ∪ U) := Finset.mem_sdiff.mpr ⟨hxP, fun hxIn =>
        (Finset.mem_union.mp hxIn).elim hxC (Finset.mem_sdiff.mp hx).2⟩
      have hFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
      have hxFloor := hFloor x hxT
      have hxHi := small_prime_lt_cut (hP x hxP).1 (hP x hxP).2 (Finset.mem_filter.mp hxS).2
      have hxSucc := Nat.succ_le_of_lt hxHi
      obtain ⟨a, t, hIdx, hxOrder, hxRaw⟩ :=
        seed_divisor_order hm4 he4 (hP x hxP).1 (by omega) hs heCases hxSeed
      have hFour := (dvd_mul_right 4 t).trans hxOrder
      rcases far_small_binary_successor_shape_of_factors hP E hm4 he4 hb hCP
          (hUS.trans hST) (fun p hp => hFloor p (hST (hUS hp))) hxOut hFactors hxSucc hFour with
          hOnly | hOne | hPair
      · obtain ⟨j, F, hj, hF, hCard, hEq⟩ := hOnly
        have hM := far_small_binary_core_multiplier_mem hb hF hCard (mul_le_cut_of_successor hxSucc hEq)
        exact far_core_seed_shape_not_dvd_below_2764 hb hIdx hM hj hxFloor hxHi hxOrder (by omega) hxRaw
      · obtain ⟨d, hd, j, F, hj, hF, hCard, hEq⟩ := hOne
        rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
        exact far_one_seed_shape_not_dvd_below_2764 hIdx (hCat d hd) (far_two_free_multiplier_mem hb hF hCard)
          hj (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw
      · obtain ⟨d, hd, f, hf, hNe, j, hj, hEq⟩ := hPair
        rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
        exact far_two_seed_shape_not_dvd_below_2764 hIdx (hCat d hd) (hCat f hf) hNe hj
          (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw)
    change 2 * K.card ≤ (S \ U).card at hTail
    rw [Finset.card_sdiff_of_subset hUS, hUCard] at hTail
    have hSize := Finset.card_le_card hUS
    omega

/-- A small seed prime needs a distinct supplier outside the ranked prefix.
The available places permit at most one such prime in this exponent window. -/
theorem core45_small_seed_card_le_one_below_2764 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 2764) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 18 → G.card ≤ 6 → K.card ≤ 1 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  change T.card ≤ 18 → G.card ≤ 6 → K.card ≤ 1
  intro hCount hG
  have hGLo : 6 ≤ G.card := core45_six_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPart : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hPlaces : 9 + 2 * K.card ≤ S.card := core45_small_seed_places_below_2764
    h hS hm4 he4 hb hCore heHi hCount hG
  omega

/-- Two large primes outside both seeds force the eleven exponent to be at least 2764. -/
theorem core45_eleven_ge_2764_of_two_large_nonseeds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 → 2 ≤ N.card → 2764 ≤ e := by
  dsimp only
  intro hCount hG hN
  by_contra! heHi
  have heCases := core45_eleven_cases_below_2764_at_six_large h hS hm4 he4 hb hCore heHi hCount hG
  have hLow := core45_at_least_two_small_seed_primes_through_2558 h hS hm4 he4 hb hCore heCases hCount hG hN
  have hHigh := core45_small_seed_card_le_one_below_2764 h hS hm4 he4 hb hCore heHi hCount hG
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (hLow.trans hHigh)

/-- The small eleven-exponent window now has a single large prime outside both seeds.
There are exactly eighteen exteriors and one small seed prime. -/
theorem core45_single_large_nonseed_cases_below_2764 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 2764) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 18 → G.card ≤ 6 → (e = 2446 ∨ e = 2458 ∨ e = 2558) ∧
      N.card = 1 ∧ (m = 5314 ∨ m = 5318) ∧ K.card = 1 ∧
      T.card = 18 ∧ S.card = 12 ∧ G.card = 6 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
  change T.card ≤ 18 → G.card ≤ 6 → (e = 2446 ∨ e = 2458 ∨ e = 2558) ∧
    N.card = 1 ∧ (m = 5314 ∨ m = 5318) ∧ K.card = 1 ∧
      T.card = 18 ∧ S.card = 12 ∧ G.card = 6
  intro hCount hG
  obtain ⟨hCases, _, hNLo, _, hBinary, _⟩ :=
    OMA.Erdos1052Z11SixLargeCasesBelow2764.core45_exponent_cases_below_2764_at_six_large
      h hS hm4 he4 hb hCore heHi hCount hG
  have hNotTwo : ¬ 2 ≤ N.card := fun hN => heHi.not_ge
    (core45_eleven_ge_2764_of_two_large_nonseeds h hS hm4 he4 hb hCore hCount hG hN)
  have hNOne : N.card = 1 := by change 1 ≤ N.card at hNLo; omega
  have hmCases : m = 5314 ∨ m = 5318 := hBinary hNOne
  have hmLow : m ≤ 5832 := by omega
  have hKLo : N.card ≤ K.card := core45_small_seed_count_ge_large_nonseed_count_through_2558
    h hS hm4 he4 hb hCore hCases hCount hG hmLow
  have hKHi : K.card ≤ 1 := core45_small_seed_card_le_one_below_2764
    h hS hm4 he4 hb hCore heHi hCount hG
  have hKOne : K.card = 1 := by omega
  have hPlaces : 9 + 2 * K.card ≤ S.card := core45_small_seed_places_below_2764
    h hS hm4 he4 hb hCore heHi hCount hG
  have hGLo : 6 ≤ G.card := core45_six_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hGEq : G.card = 6 := le_antisymm hG hGLo
  have hPart : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hEven : T.card % 2 = 0 := core45_even_exterior_card h hS hm4 he4 hb hCore
  refine ⟨?_, hNOne, hmCases, hKOne, by omega, by omega, hGEq⟩
  refine hCases.resolve_left fun he => hNotTwo ?_
  exact OMA.Erdos1052Z11ExcludeSingleLargeNonseedAt2362.core45_eleven_at_2362_requires_two_large_nonseeds
    h hS hm4 he4 hb hCore he hCount hG

/-- At most six large exterior primes force an eleven exponent of at least 2446. -/
theorem core45_eleven_ge_2446_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 2446 ≤ n.factorization 11 := by
  dsimp only
  intro hCount hG
  by_contra! hSmall
  have hCases := (core45_single_large_nonseed_cases_below_2764 h hS hm4 he4 hb hCore
    (by omega) hCount hG).1
  omega

#print axioms core45_small_seed_places_below_2764
#print axioms core45_small_seed_card_le_one_below_2764
#print axioms core45_eleven_ge_2764_of_two_large_nonseeds
#print axioms core45_single_large_nonseed_cases_below_2764
#print axioms core45_eleven_ge_2446_at_six_large

end OMA.Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764
