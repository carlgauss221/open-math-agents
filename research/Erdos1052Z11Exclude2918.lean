import Erdos1052Z11Exclude2894TwoLargeNonseeds
import Erdos1052Z11ElevenSeedShapesAt2918
import Erdos1052Z11PrefixSeedExclusionAt2918
import Erdos1052Z11SplitNonseedWeightsAt2918

namespace OMA.Erdos1052Z11Exclude2918

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Exclude2894TwoLargeNonseeds (core45_eleven_exponent_ge_2918_at_most_six_large)
open OMA.Erdos1052Z11SeedShapeObstructionsAt2894
  (FarSeedShapeChecks NearSeedShapeChecks core45_far_seed_shape_obstruction core45_near_seed_shape_obstruction
    far_seed_shape_checks_at_2894 near_seed_shape_checks_at_2894)
open OMA.Erdos1052Z11ElevenSeedShapesAt2918
  (far_core_eleven_shape_not_dvd_at_2918 far_one_eleven_shape_not_dvd_at_2918
    far_two_eleven_shape_not_dvd_at_2918 near_core_eleven_shape_not_dvd_at_2918
    near_one_eleven_shape_not_dvd_at_2918 near_two_eleven_shape_not_dvd_at_2918)
open OMA.Erdos1052Z11SplitNonseedWeightsAt2918
  (binary_exponent_le_8612_of_split_suppliers_at_2918 core45_binary_half_cases_at_2918_after_weight_cut
    core45_binary_half_mem_at_2918)
open OMA.Erdos1052Z11SplitNonseedWeightsAt2894 (splitSupplierBinaryHalvesAt2894)
open OMA.Erdos1052Z11TwoLargeNonseedDistinctSuppliers (core45_two_large_nonseeds_have_binary_and_eleven_suppliers)
open OMA.Erdos1052Z11SmallSeedCountsAt2894 (core45_small_seed_support_bounds_of_composite_eleven)
open OMA.Erdos1052Z11PrefixSeedExclusionAt2894
  (far_prefix_prime_not_dvd_binary_at_2894 near_prefix_prime_not_dvd_binary_at_2894)
open OMA.Erdos1052Z11PrefixSeedExclusionAt2918
  (far_prefix_prime_not_dvd_eleven_at_2918 near_prefix_prime_not_dvd_eleven_at_2918)
open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedIndicesBelow2764)
open OMA.Erdos1052Z11SeedShapesAt2894 (seedIndicesAt2894)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_726)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11SixLargeHalfPrime (core45_binary_half_prime_at_six_large)
open OMA.Erdos1052Z11SixLargePrimeElevenHalf (core45_eleven_half_prime_at_six_large)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExcludeSixLargeThrough1726 (small_seed_count_le_remaining_places)
open OMA.Erdos1052Z11SixLargeSeedCountCases (core45_six_large_seed_count_cases)
open OMA.Erdos1052Z11AtLeastTwoLargeNonseeds (core45_two_or_three_large_nonseeds_at_six_large)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private small_prime_lt_cut from Erdos1052Z11ExcludeSixLargeThrough1726
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 34000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 18000

private theorem eleven_seed_composite_at_2918 :
    let Y := (1 + (11 : ℕ) ^ 2918) / 122
    1 < Y ∧ ¬ Y.Prime := by
  let Y := (1 + (11 : ℕ) ^ 2918) / 122
  have hY : 2 < Y ∧ FermatCheck Y 2 10200 := by dsimp only [Y, FermatCheck]; decide +kernel
  exact ⟨(by decide : (1 : ℕ) ≤ 2).trans_lt hY.1, not_prime_of_fermat_check (by decide) hY.1 hY.2⟩

private theorem far_checks_at_2918 : FarSeedShapeChecks 11 1459 :=
  ⟨far_core_eleven_shape_not_dvd_at_2918, far_one_eleven_shape_not_dvd_at_2918,
    far_two_eleven_shape_not_dvd_at_2918⟩

private theorem near_checks_at_2918 : NearSeedShapeChecks 11 1459 :=
  ⟨near_core_eleven_shape_not_dvd_at_2918, near_one_eleven_shape_not_dvd_at_2918,
    near_two_eleven_shape_not_dvd_at_2918⟩

/-- Both possible counts of large primes outside the seeds exclude the
   eleven exponent 2918. -/
theorem core45_eleven_ne_2918_at_most_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → n.factorization 11 ≠ 2918 := by
  intro P T G hCount hG he
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let B := G.filter (fun p => p ∣ X)
  let D := G.filter (fun p => p ∣ Y)
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  have heEq : e = 2918 := he
  change m % 4 = 2 at hm4
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have hIndex := core45_binary_half_mem_at_2918 h hS hm4 he4 hb hCore he hCount hG
  have hsPrime : s.Prime := core45_binary_half_prime_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have htPrime : Nat.Prime 1459 := by norm_num
  have htOdd : Odd 1459 := by decide
  have hYComposite : 1 < Y ∧ ¬ Y.Prime := by dsimp only [Y]; rw [heEq]; exact eleven_seed_composite_at_2918
  obtain ⟨hKLo, hKFull, hElevenSmall⟩ := core45_small_seed_support_bounds_of_composite_eleven
    h hS hm4 he4 hb hCore hIndex hYComposite hCount hG
  change N.card ≤ 1 + K.card at hKLo
  change (s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323) → N.card ≤ K.card at hKFull
  have hNRange : 2 ≤ N.card ∧ N.card ≤ 3 :=
    core45_two_or_three_large_nonseeds_at_six_large h hS hm4 he4 hb hCore hCount hG
  obtain ⟨hNLo, hNHi⟩ := hNRange
  have hSmall : S.card ≤ 12 := (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).1
  have hYSmall (hN3 : N.card = 3) : ∃ y ∈ S, y ∣ Y := by
    have hCases := core45_six_large_seed_count_cases h hS hm4 he4 hb hCore hCount hG
    change (B.card = 2 ∧ D.card = 2 ∧ N.card = 2) ∨
      (B.card = 3 ∧ D.card = 1 ∧ N.card = 2) ∨
      (B.card = 2 ∧ D.card = 1 ∧ N.card = 3) at hCases
    exact hElevenSmall (by change D.card = 1; omega)
  have hTwo (hN2 : N.card = 2) : (2, s) ∈ seedIndicesBelow2764 ∧ 2 ≤ K.card := by
    obtain ⟨r, q, p, z, _, _, _, hzD, _, _, hqBefore, _, hqDvd, _, hrWeight, hBudget⟩ :=
      core45_two_large_nonseeds_have_binary_and_eleven_suppliers h hS hm4 he4 hb hCore hCount hG hN2
    have hzSeed : z ∣ Y := (Finset.mem_filter.mp hzD).2
    have hzFixed : z ∣ (1 + (11 : ℕ) ^ 2918) / 122 := by rw [← heEq]; exact hzSeed
    have hmHi := binary_exponent_le_8612_of_split_suppliers_at_2918 hrWeight hBudget hqBefore hqDvd hzFixed
    obtain ⟨_, hsCases, hsOld⟩ :=
      core45_binary_half_cases_at_2918_after_weight_cut h hS hm4 he4 hb hCore he hCount hG hmHi
    have hsGood : s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323 :=
      (by decide +kernel : ∀ k ∈ splitSupplierBinaryHalvesAt2894, k ≠ 3041 ∧ k ≠ 5147 ∧ k ≠ 5323)
        s hsCases
    have hK := hKFull hsGood
    exact ⟨hsOld, by omega⟩
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by rw [heEq]; decide +kernel
  have hYRaw {x : ℕ} (hx : x ∣ Y) : x ∣ 11 ^ (2 * 1459) + 1 := by
    rw [Nat.add_comm]
    change x ∣ 1 + (11 : ℕ) ^ 2918
    rw [← heEq]
    exact hx.trans (Nat.div_dvd_of_dvd h122)
  have hXRaw {x : ℕ} (hx : x ∣ X) : x ∣ 2 ^ (2 * s) + 1 := by
    rw [hmEq]
    exact hx.trans (Nat.div_dvd_of_dvd h5)
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hP11 : 11 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 11)
  have hSP (p : ℕ) (hp : p ∈ S) : p ∈ P :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime := (hP p (hSP p hp)).1
  obtain ⟨hClosure, _, _, hNoB, _, _, _, hNoE⟩ := facts hP (supported_eleven (e := e)) E
  have hKSub (U : Finset ℕ) (hNo : ∀ p ∈ U, (¬ p ∣ X) ∧ (¬ p ∣ Y)) : K ⊆ S \ U := by
    intro p hp
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hpSeed.elim (hNo p hpU).1 (hNo p hpU).2⟩
  have hCovered (U : Finset ℕ) (hNo : ∀ p ∈ U, (¬ p ∣ X) ∧ (¬ p ∣ Y))
      (hCard : (S \ U).card ≤ K.card) {y : ℕ} (hyS : y ∈ S) :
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
    have hNearNo (x : ℕ) (hxP : x.Prime) (hxCat : x ∈ closePrimes ∨ x ∈ nearNinePrimeList) :
        (¬ x ∣ X) ∧ (¬ x ∣ Y) := by
      refine ⟨?_, ?_⟩
      · dsimp only [X]
        rw [← hmEq]
        exact near_prefix_prime_not_dvd_binary_at_2894 hxCat hIndex hxP
      · dsimp only [Y]
        rw [heEq]
        exact near_prefix_prime_not_dvd_eleven_at_2918 hxCat hxP
    have hUNo (x : ℕ) (hx : x ∈ U) := hNearNo x (hPrime x (hUS hx)) (hCat x hx)
    have hNeClose {x : ℕ} (hxS : x ∈ S) (hxSeed : x ∣ X ∨ x ∣ Y) : x ≠ c := by
      intro hxEq
      subst x
      have hNo := hNearNo c (hPrime c hxS) (Or.inl hc)
      exact hxSeed.elim hNo.1 hNo.2
    have hRCard : (S \ U).card ≤ 2 := by rw [Finset.card_sdiff_of_subset hUS, hUCard]; omega
    by_cases hN2 : N.card = 2
    · obtain ⟨hsOld, hK2⟩ := hTwo hN2
      have hPlaces := small_seed_count_le_remaining_places hP hP11 E h5 h122 hUNo (by
        intro x hx hFactors hxSeed
        have hxNe := hNeClose (Finset.mem_sdiff.mp hx).1 hxSeed
        rcases hxSeed with hxX | hxY
        · exact core45_near_seed_shape_obstruction h hS hm4 he4 hb hCore hc hcDvd hxNe
            (near_seed_shape_checks_at_2894 (Or.inl hsOld)) (Or.inl rfl) hsPrime hsOdd (hXRaw hxX)
            hCount hUS hCat hx hFactors
        · exact core45_near_seed_shape_obstruction h hS hm4 he4 hb hCore hc hcDvd hxNe near_checks_at_2918
            (Or.inr rfl) htPrime htOdd (hYRaw hxY) hCount hUS hCat hx hFactors)
      change 2 * K.card ≤ (S \ U).card at hPlaces
      omega
    · have hN3 : N.card = 3 := by omega
      have hK2 : 2 ≤ K.card := by omega
      obtain ⟨y, hyS, hyY⟩ := hYSmall hN3
      have hyR := hKSub U hUNo (Finset.mem_filter.mpr ⟨hyS, Or.inr hyY⟩)
      exact core45_near_seed_shape_obstruction h hS hm4 he4 hb hCore hc hcDvd (hNeClose hyS (Or.inr hyY))
        near_checks_at_2918 (Or.inr rfl) htPrime htOdd (hYRaw hyY) hCount hUS hCat hyR
        (hCovered U hUNo (hRCard.trans hK2) hyS)
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcDvd => hClose ⟨c, hc, hcDvd⟩
    obtain ⟨U, hUS, hUCard, _, hCat⟩ :=
      core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore hAbsent
    change U ⊆ S at hUS
    have hUNo (x : ℕ) (hx : x ∈ U) : (¬ x ∣ X) ∧ (¬ x ∣ Y) := by
      refine ⟨?_, ?_⟩
      · dsimp only [X]
        rw [← hmEq]
        exact far_prefix_prime_not_dvd_binary_at_2894 (hCat x hx) hIndex (hPrime x (hUS hx))
      · dsimp only [Y]
        rw [heEq]
        exact far_prefix_prime_not_dvd_eleven_at_2918 (hCat x hx) (hPrime x (hUS hx))
    have hRCard : (S \ U).card ≤ 3 := by rw [Finset.card_sdiff_of_subset hUS, hUCard]; omega
    have hPacking (hBin : FarSeedShapeChecks 2 s) (hK2 : 2 ≤ K.card) : False := by
      have hPlaces := small_seed_count_le_remaining_places hP hP11 E h5 h122 hUNo (by
        intro x hx hFactors hxSeed
        rcases hxSeed with hxX | hxY
        · exact core45_far_seed_shape_obstruction h hS hm4 he4 hb hCore hAbsent hBin
            (Or.inl rfl) hsPrime hsOdd (hXRaw hxX) hUS hCat hx hFactors
        · exact core45_far_seed_shape_obstruction h hS hm4 he4 hb hCore hAbsent far_checks_at_2918
            (Or.inr rfl) htPrime htOdd (hYRaw hxY) hUS hCat hx hFactors)
      change 2 * K.card ≤ (S \ U).card at hPlaces
      omega
    by_cases hN2 : N.card = 2
    · obtain ⟨hsOld, hK2⟩ := hTwo hN2
      exact hPacking (far_seed_shape_checks_at_2894 (Or.inl hsOld)) hK2
    · have hN3 : N.card = 3 := by omega
      by_cases hsGood : s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323
      · have hK3 := hKFull hsGood
        obtain ⟨y, hyS, hyY⟩ := hYSmall hN3
        have hyR := hKSub U hUNo (Finset.mem_filter.mpr ⟨hyS, Or.inr hyY⟩)
        exact core45_far_seed_shape_obstruction h hS hm4 he4 hb hCore hAbsent far_checks_at_2918
          (Or.inr rfl) htPrime htOdd (hYRaw hyY) hUS hCat hyR (hCovered U hUNo (by omega) hyS)
      · have hsBad : s = 3041 ∨ s = 5147 ∨ s = 5323 := by omega
        have hsTag : (2, s) ∈ seedIndicesAt2894 := by
          rcases hsBad with hEq | hEq | hEq <;> rw [hEq] <;> decide +kernel
        exact hPacking (far_seed_shape_checks_at_2894 (Or.inr hsTag)) (by omega)

private theorem prime_half_eq_1459 {t : ℕ} (ht : t.Prime) (hLo : 1459 ≤ t) (hHi : t < 1471) : t = 1459 := by
  interval_cases t <;> norm_num at ht
  rfl

/-- The first surviving eleven half-index is at least 1471. -/
theorem core45_eleven_exponent_ge_2942_at_most_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 2942 ≤ n.factorization 11 := by
  intro P T G hCount hG
  have heLo := core45_eleven_exponent_ge_2918_at_most_six_large h hS hm4 he4 hb hCore hCount hG
  have heNe := core45_eleven_ne_2918_at_most_six_large h hS hm4 he4 hb hCore hCount hG
  have ht := core45_eleven_half_prime_at_six_large h hS hm4 he4 hb hCore hCount hG
  by_contra! heHi
  have htEq := prime_half_eq_1459 ht (by omega) (by omega)
  omega

#print axioms core45_eleven_ne_2918_at_most_six_large
#print axioms core45_eleven_exponent_ge_2942_at_most_six_large

end OMA.Erdos1052Z11Exclude2918
