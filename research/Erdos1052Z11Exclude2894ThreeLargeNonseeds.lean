import Erdos1052Z11SmallSeedCountsAt2894
import Erdos1052Z11PrefixSeedExclusionAt2894
import Erdos1052Z11SeedShapesAt2894
import Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764
import Erdos1052Z11SixLargeSmallSupport
import Erdos1052Z11ExcludeBelow2764

namespace OMA.Erdos1052Z11Exclude2894ThreeLargeNonseeds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SmallSeedCountsAt2894 (core45_small_seed_counts_of_three_large_nonseeds_at_2894)
open OMA.Erdos1052Z11CompositeSeedBlocksAt2894 (core45_binary_half_mem_at_2894)
open OMA.Erdos1052Z11PrefixSeedExclusionAt2894
  (far_prefix_prime_not_dvd_binary_at_2894 far_prefix_prime_not_dvd_eleven_at_2894
    near_prefix_prime_not_dvd_binary_at_2894 near_prefix_prime_not_dvd_eleven_at_2894)
open OMA.Erdos1052Z11SeedShapesAt2894
  (seedIndicesAt2894 far_core_seed_shape_not_dvd_at_2894 far_one_seed_shape_not_dvd_at_2894
    far_two_seed_shape_not_dvd_at_2894 near_core_eleven_shape_not_dvd_at_2894
    near_one_eleven_shape_not_dvd_at_2894 near_two_eleven_shape_not_dvd_at_2894)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11SixLargeHalfPrime (core45_binary_half_prime_at_six_large)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_726)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearMinimumSupport (available_factors_data)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_sixth_exterior_cutoff_with_first_min)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11FarSmallBinarySuccessorShapes
  (small_binary_successor_shape_for_cover_of_factors far_small_binary_successor_shape_of_factors)
open OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers (far_small_binary_core_multiplier_mem)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11ExcludeSixLargeThrough1726 (small_seed_count_le_remaining_places)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open OMA.Erdos1052Z11ExcludeBelow2764 (core45_eleven_exponent_ge_2894_at_most_six_large)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
  (elevenSurvivors61390 mem_elevenSurvivors61390 additional_eleven_survivor_range
    core45_eleven_half_index_mem_at_six_large)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve (nearSixteenElevenSurvivors nearUpperElevenExcluded)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open private excluded_of_page_zero from Erdos1052Z11SixLargeElevenCatalogAfter2764
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private small_prime_lt_cut mul_le_cut_of_successor from Erdos1052Z11ExcludeSixLargeThrough1726
open private close_mem_exterior from Erdos1052Z11NearSevenSmallExteriorProduct

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4000

/-- Exponent 2894 is impossible when three large primes divide neither seed.
   A small eleven seed divisor requires a factor beyond a saturated prefix
   and seed support. At the three exceptional binary indices, both seeds
   require distinct suppliers beyond the prefix. -/
theorem core45_eleven_ne_2894_of_three_large_nonseeds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ p ∣ 1 + 11 ^ n.factorization 11)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 3 → n.factorization 11 ≠ 2894 := by
  intro P T G N hCount hG hN he
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  have heEq : e = 2894 := he
  change m % 4 = 2 at hm4
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have hIndex := core45_binary_half_mem_at_2894 h hS hm4 he4 hb hCore he hCount hG
  have hSmall : S.card ≤ 12 := (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).1
  obtain ⟨hK2, hK3, y, hyS, hyY⟩ :=
    core45_small_seed_counts_of_three_large_nonseeds_at_2894 h hS hm4 he4 hb hCore he hCount hG hN
  change 2 ≤ K.card at hK2
  change (s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323) → 3 ≤ K.card at hK3
  change y ∈ S at hyS
  change y ∣ Y at hyY
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hP11 : 11 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 11)
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hSP (p : ℕ) (hp : p ∈ S) : p ∈ P := (Finset.mem_sdiff.mp (hST hp)).1
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime := (hP p (hSP p hp)).1
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by rw [heEq]; decide +kernel
  obtain ⟨hClosure, _, _, hNoB, _, _, _, hNoE⟩ := facts hP (supported_eleven (e := e)) E
  have hYOrder {x : ℕ} (hxP : x.Prime) (hxLo : 58922351164924629223 ≤ x) (hxY : x ∣ Y) :
      4 * 1447 ∣ x - 1 ∧ x ∣ 11 ^ (2 * 1447) + 1 := by
    have hxRaw : x ∣ 1 + (11 : ℕ) ^ (2 * 1447) := by
      change x ∣ 1 + (11 : ℕ) ^ 2894
      rw [← heEq]
      exact hxY.trans (Nat.div_dvd_of_dvd h122)
    have hxOrder := four_mul_index_dvd_prime_sub_one_of_eleven_seed hxP (by omega : 61 < x)
      (by norm_num : Nat.Prime 1447) (by decide : Odd 1447) hxRaw
    exact ⟨hxOrder, by simpa only [Nat.add_comm] using hxRaw⟩
  have hKSub (U : Finset ℕ) (hNo : ∀ p ∈ U, (¬ p ∣ X) ∧ (¬ p ∣ Y)) : K ⊆ S \ U := by
    intro p hp
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hpSeed.elim (hNo p hpU).1 (hNo p hpU).2⟩
  have hTailCard (U : Finset ℕ) (hUS : U ⊆ S) : (S \ U).card = S.card - U.card :=
    Finset.card_sdiff_of_subset hUS
  have hCovered (U : Finset ℕ) (hNo : ∀ p ∈ U, (¬ p ∣ X) ∧ (¬ p ∣ Y))
      (hCard : (S \ U).card ≤ K.card) :
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ y + 1 → r ∈ C ∪ U := by
    have hSaturated : S \ U ⊆ K := (Finset.eq_of_subset_of_card_le (hKSub U hNo) hCard).ge
    intro r hrPrime hrTwo hrEleven hrDvd
    by_contra hrOut
    have hrP := hClosure r hrPrime hrTwo (by simpa using hrEleven) y (hSP y hyS) hrDvd
    have hyCut := small_prime_lt_cut (hPrime y hyS) (hP y (hSP y hyS)).2 (Finset.mem_filter.mp hyS).2
    have hrCut := (Nat.le_of_dvd (Nat.succ_pos y) hrDvd).trans (Nat.succ_le_of_lt hyCut)
    have hrT := Finset.mem_sdiff.mpr ⟨hrP, fun hrC => hrOut (Finset.mem_union_left U hrC)⟩
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hrT, hrCut⟩
    have hrR : r ∈ S \ U :=
      Finset.mem_sdiff.mpr ⟨hrS, fun hrU => hrOut (Finset.mem_union_right C hrU)⟩
    rcases (Finset.mem_filter.mp (hSaturated hrR)).2 with hrX | hrY
    · exact hNoB r hrPrime hrTwo (by simpa using hrEleven)
        (hrX.trans (Nat.div_dvd_of_dvd h5)) y (hSP y hyS) hrDvd
    · exact hNoE r hrPrime hrTwo (by simpa using hrEleven)
        (hrY.trans (Nat.div_dvd_of_dvd h122)) y (hSP y hyS) hrDvd
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcDvd⟩ := hClose
    obtain ⟨U, hUS, hUCard, _, hCat⟩ :=
      core45_near_ten_small_prefix_weight_le_726 h hS hm4 he4 hb hCore hc hcDvd hCount
    change U ⊆ S at hUS
    have hUNo (p : ℕ) (hp : p ∈ U) : (¬ p ∣ X) ∧ (¬ p ∣ Y) := by
      refine ⟨?_, ?_⟩
      · dsimp only [X]
        rw [← hmEq]
        exact near_prefix_prime_not_dvd_binary_at_2894 (hCat p hp) hIndex (hPrime p (hUS hp))
      · dsimp only [Y]
        rw [heEq]
        exact near_prefix_prime_not_dvd_eleven_at_2894 (hCat p hp) (hPrime p (hUS hp))
    have hRCard : (S \ U).card ≤ K.card := by rw [hTailCard U hUS, hUCard]; omega
    have hFactors := hCovered U hUNo hRCard
    have hyR := hKSub U hUNo (Finset.mem_filter.mpr ⟨hyS, Or.inr hyY⟩)
    obtain ⟨hyP, hyC⟩ := Finset.mem_sdiff.mp (hST hyS)
    have hyNe : y ≠ c := by
      intro hyEq
      subst y
      have hyFixed : c ∣ (1 + (11 : ℕ) ^ 2894) / 122 := by
        rw [← heEq]
        exact hyY
      exact near_prefix_prime_not_dvd_eleven_at_2894 (Or.inl hc) (hPrime c hyS) hyFixed
    let D := insert c C
    let V := U.erase c
    have hcP : c ∈ P := (Finset.mem_sdiff.mp (close_mem_exterior h hb hc hcDvd)).1
    have hDP : D ⊆ P := Finset.insert_subset hcP hCP
    have hV (p : ℕ) (hp : p ∈ V) : p ∈ P \ D := by
      obtain ⟨hpNe, hpU⟩ := Finset.mem_erase.mp hp
      obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hST (hUS hpU))
      exact Finset.mem_sdiff.mpr ⟨hpP, fun hpD => (Finset.mem_insert.mp hpD).elim hpNe hpC⟩
    have hyD : y ∈ P \ D :=
      Finset.mem_sdiff.mpr ⟨hyP, fun hyD => (Finset.mem_insert.mp hyD).elim hyNe hyC⟩
    have hyOut : y ∈ P \ (D ∪ V) := Finset.mem_sdiff.mpr ⟨hyP,
      fun hyIn => (Finset.mem_union.mp hyIn).elim (Finset.mem_sdiff.mp hyD).2
        (fun hyV => (Finset.mem_sdiff.mp hyR).2 (Finset.mem_of_mem_erase hyV))⟩
    obtain ⟨p, _, _, _, _, _, _, _, _, _, _, _, hpList, _, _, _, _,
      _, _, _, _, _, _, _, hpMin, _⟩ :=
      core45_near_sixth_exterior_cutoff_with_first_min h hS hm4 he4 hb hCore hc hcDvd hCount
    have hFloor (q : ℕ) (hq : q ∈ P \ D) : 58922351164924629223 ≤ q :=
      (near_first_candidate_floor (p := p) hb hc hpList).trans (hpMin q hq)
    have hVCat (q : ℕ) (hq : q ∈ V) : q ∈ nearNinePrimeList := by
      refine (hCat q (Finset.mem_of_mem_erase hq)).resolve_left fun hqClose => ?_
      have hQSmall : q < 58922351164924629223 := by fin_cases hqClose <;> decide +kernel
      exact hQSmall.not_ge (hFloor q (hV q hq))
    have hyFloor := hFloor y hyD
    have hyHi := small_prime_lt_cut (hP y hyP).1 (hP y hyP).2 (Finset.mem_filter.mp hyS).2
    have hySucc := Nat.succ_le_of_lt hyHi
    obtain ⟨hyOrder, hyRaw⟩ := hYOrder (hPrime y hyS) hyFloor hyY
    have hFour := (dvd_mul_right 4 1447).trans hyOrder
    have hFactorsD (r : ℕ) (hr : r.Prime) (hrTwo : r ≠ 2) (hr11 : r ≠ 11)
        (hrDvd : r ∣ y + 1) : r ∈ D ∪ V := by
      rcases Finset.mem_union.mp (hFactors r hr hrTwo hr11 hrDvd) with hrC | hrU
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hrC)
      · rcases eq_or_ne r c with rfl | hrNe
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hrNe, hrU⟩)
    obtain ⟨_, hAvailable, hNo11, hCover, hCoreFloor⟩ := available_factors_data hb hc
    rcases small_binary_successor_shape_for_cover_of_factors hP E hm4 he4 hDP
        hAvailable hNo11 hCover hCoreFloor hV (fun q hq => hFloor q (hV q hq))
        hyOut hFactorsD hySucc hFour with hOnly | hOne | hPair
    · obtain ⟨j, F, hj, hF, hCard, hEq⟩ := hOnly
      exact near_core_eleven_shape_not_dvd_at_2894 hb hc hF hCard hj hyFloor hyHi
        hyOrder (by omega) hyRaw
    · obtain ⟨d, hd, j, F, hj, hF, hCard, hEq⟩ := hOne
      rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
      exact near_one_eleven_shape_not_dvd_at_2894 hb hc (hVCat d hd)
        hF hCard hj (mul_le_cut_of_successor hySucc hEq) hyFloor hyHi hyOrder (by omega) hyRaw
    · obtain ⟨d, hd, f, hf, hNe, j, hj, hEq⟩ := hPair
      rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
      exact near_two_eleven_shape_not_dvd_at_2894 (hVCat d hd) (hVCat f hf) hNe hj
        (mul_le_cut_of_successor hySucc hEq) hyFloor hyHi hyOrder (by omega) hyRaw
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c, hc, hcD⟩
    obtain ⟨U, hUS, hUCard, _, hCat⟩ :=
      core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore hAbsent
    change U ⊆ S at hUS
    have hUNo (p : ℕ) (hp : p ∈ U) : (¬ p ∣ X) ∧ (¬ p ∣ Y) := by
      refine ⟨?_, ?_⟩
      · dsimp only [X]
        rw [← hmEq]
        exact far_prefix_prime_not_dvd_binary_at_2894 (hCat p hp) hIndex (hPrime p (hUS hp))
      · dsimp only [Y]
        rw [heEq]
        exact far_prefix_prime_not_dvd_eleven_at_2894 (hCat p hp) (hPrime p (hUS hp))
    have hRCard : (S \ U).card ≤ 3 := by rw [hTailCard U hUS, hUCard]; omega
    have hFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
    have hFarShape {x a t : ℕ} (hx : x ∈ S \ U)
        (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 → r ∈ C ∪ U)
        (hIdx : (a, t) ∈ seedIndicesAt2894) (hxOrder : 4 * t ∣ x - 1)
        (hxRaw : x ∣ a ^ (2 * t) + 1) : False := by
      have hxS := (Finset.mem_sdiff.mp hx).1
      have hxT := hST hxS
      obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
      have hxOut : x ∈ P \ (C ∪ U) := Finset.mem_sdiff.mpr ⟨hxP, fun hxIn =>
        (Finset.mem_union.mp hxIn).elim hxC (Finset.mem_sdiff.mp hx).2⟩
      have hxFloor := hFloor x hxT
      have hxHi := small_prime_lt_cut (hP x hxP).1 (hP x hxP).2 (Finset.mem_filter.mp hxS).2
      have hxSucc := Nat.succ_le_of_lt hxHi
      have hFour := (dvd_mul_right 4 t).trans hxOrder
      rcases far_small_binary_successor_shape_of_factors hP E hm4 he4 hb hCP
          (hUS.trans hST) (fun p hp => hFloor p (hST (hUS hp))) hxOut hFactors hxSucc hFour with
          hOnly | hOne | hPair
      · obtain ⟨j, F, hj, hF, hCard, hEq⟩ := hOnly
        have hM := far_small_binary_core_multiplier_mem hb hF hCard (mul_le_cut_of_successor hxSucc hEq)
        exact far_core_seed_shape_not_dvd_at_2894 hb hIdx hM hj hxFloor hxHi hxOrder (by omega) hxRaw
      · obtain ⟨d, hd, j, F, hj, hF, hCard, hEq⟩ := hOne
        rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
        exact far_one_seed_shape_not_dvd_at_2894 hIdx (hCat d hd) (far_two_free_multiplier_mem hb hF hCard)
          hj (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw
      · obtain ⟨d, hd, f, hf, hNe, j, hj, hEq⟩ := hPair
        rw [Nat.mul_assoc (2 * 11 ^ j) d] at hEq
        exact far_two_seed_shape_not_dvd_at_2894 hIdx (hCat d hd) (hCat f hf) hNe hj
          (mul_le_cut_of_successor hxSucc hEq) hxFloor hxHi hxOrder (by omega) hxRaw
    have hIdxY : (11, 1447) ∈ seedIndicesAt2894 := by decide +kernel
    by_cases hsGood : s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323
    · have hyR := hKSub U hUNo (Finset.mem_filter.mpr ⟨hyS, Or.inr hyY⟩)
      obtain ⟨hyOrder, hyRaw⟩ := hYOrder (hPrime y hyS) (hFloor y (hST hyS)) hyY
      exact hFarShape hyR (hCovered U hUNo (hRCard.trans (hK3 hsGood))) hIdxY hyOrder hyRaw
    · have hsBad : s = 3041 ∨ s = 5147 ∨ s = 5323 := by omega
      have hIdxB : (2, s) ∈ seedIndicesAt2894 := by
        rcases hsBad with hEq | hEq | hEq <;> rw [hEq] <;> decide +kernel
      have hsPrime : s.Prime := core45_binary_half_prime_at_six_large h hS hm4 he4 hb hCore hCount hG
      have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
      have hPlaces := small_seed_count_le_remaining_places hP hP11 E h5 h122 hUNo (by
        intro x hx hFactors hxSeed
        have hxS := (Finset.mem_sdiff.mp hx).1
        have hxPrime := hPrime x hxS
        have hxLo := hFloor x (hST hxS)
        rcases hxSeed with hxX | hxY
        · have hxRaw : x ∣ 2 ^ (2 * s) + 1 := by
            rw [hmEq]
            exact hxX.trans (Nat.div_dvd_of_dvd h5)
          have hxOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed hxPrime (by omega : 5 < x)
            hsPrime hsOdd hxRaw
          exact hFarShape hx hFactors hIdxB hxOrder hxRaw
        · obtain ⟨hxOrder, hxRaw⟩ := hYOrder hxPrime hxLo hxY
          exact hFarShape hx hFactors hIdxY hxOrder hxRaw)
      change 2 * K.card ≤ (S \ U).card at hPlaces
      omega

#print axioms core45_eleven_ne_2894_of_three_large_nonseeds

private theorem eleven_half_index_eq_1447_of_lt_1459 {t : ℕ}
    (ht : t ∈ elevenSurvivors61390) (hLo : 1447 ≤ t) (hHi : t < 1459) : t = 1447 := by
  rcases mem_elevenSurvivors61390.mp ht with hShort | hShort | hOld | hNew
  · omega
  · omega
  · have hNear : t ∈ nearSixteenElevenSurvivors :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hOld).1).1
    rcases Finset.mem_union.mp hNear with hInitial | hUpper
    · have hBelow : ∀ s ∈ elevenSurvivors, s < 1447 := by decide +kernel
      exact ((hBelow t hInitial).not_ge hLo).elim
    · obtain ⟨hPrimeMem, hExcluded⟩ := Finset.mem_sdiff.mp hUpper
      have hPrime := (Finset.mem_filter.mp hPrimeMem).2
      have hCases : t = 1447 ∨ t = 1451 ∨ t = 1453 := by
        interval_cases t <;> norm_num at hPrime <;> norm_num
      rcases hCases with rfl | rfl | rfl
      · rfl
      · exact (hExcluded (excluded_of_page_zero (row := (1451, 382396541)) (by decide +kernel))).elim
      · exact (hExcluded (excluded_of_page_zero (row := (1453, 4359001)) (by decide +kernel))).elim
  · have hStart := (additional_eleven_survivor_range hNew).1
    omega

/-- The next possible eleven exponent with three large primes outside the
   seeds is at least 2918. -/
theorem core45_eleven_ge_2918_of_three_large_nonseeds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ p ∣ 1 + 11 ^ n.factorization 11)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 3 → 2918 ≤ n.factorization 11 := by
  dsimp only
  intro hCount hG hN
  have he := core45_eleven_exponent_ge_2894_at_most_six_large h hS hm4 he4 hb hCore hCount hG
  have hNe := core45_eleven_ne_2894_of_three_large_nonseeds h hS hm4 he4 hb hCore hCount hG hN
  by_contra! hShort
  have ht := core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  have htEq := eleven_half_index_eq_1447_of_lt_1459 ht (by omega) (by omega)
  omega

#print axioms core45_eleven_ge_2918_of_three_large_nonseeds

end OMA.Erdos1052Z11Exclude2894ThreeLargeNonseeds
