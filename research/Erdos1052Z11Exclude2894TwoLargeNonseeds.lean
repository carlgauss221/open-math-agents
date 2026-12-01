import Erdos1052Z11Exclude2894ThreeLargeNonseeds
import Erdos1052Z11SeedShapeObstructionsAt2894
import Erdos1052Z11SplitNonseedWeightsAt2894
import Erdos1052Z11TwoLargeNonseedDistinctSuppliers

namespace OMA.Erdos1052Z11Exclude2894TwoLargeNonseeds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Exclude2894ThreeLargeNonseeds (core45_eleven_ne_2894_of_three_large_nonseeds)
open OMA.Erdos1052Z11SeedShapeObstructionsAt2894
  (core45_far_seed_shape_obstruction_at_2894 core45_near_seed_shape_obstruction_at_2894)
open OMA.Erdos1052Z11SplitNonseedWeightsAt2894
  (binary_exponent_le_8556_of_split_suppliers_at_2894 core45_binary_half_cases_at_2894_after_weight_cut
    splitSupplierBinaryHalvesAt2894)
open OMA.Erdos1052Z11TwoLargeNonseedDistinctSuppliers
  (core45_two_large_nonseeds_have_binary_and_eleven_suppliers)
open OMA.Erdos1052Z11CompositeSeedBlocksAt2894 (core45_binary_half_mem_at_2894)
open OMA.Erdos1052Z11SmallSeedCountsAt2894 (core45_small_seed_support_bounds_at_2894)
open OMA.Erdos1052Z11PrefixSeedExclusionAt2894
  (far_prefix_prime_not_dvd_binary_at_2894 far_prefix_prime_not_dvd_eleven_at_2894
    near_prefix_prime_not_dvd_binary_at_2894 near_prefix_prime_not_dvd_eleven_at_2894)
open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedIndicesBelow2764)
open OMA.Erdos1052Z11SeedShapesAt2894 (seedIndicesAt2894)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_726)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11SixLargeHalfPrime (core45_binary_half_prime_at_six_large)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExcludeSixLargeThrough1726 (small_seed_count_le_remaining_places)
open OMA.Erdos1052Z11ExcludeBelow2764 (core45_eleven_exponent_ge_2894_at_most_six_large)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (core45_eleven_half_index_mem_at_six_large)
open OMA.Erdos1052Z11AtLeastTwoLargeNonseeds (core45_two_or_three_large_nonseeds_at_six_large)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private eleven_half_index_eq_1447_of_lt_1459 from Erdos1052Z11Exclude2894ThreeLargeNonseeds

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4000

/-- With two large primes outside the seeds, the split suppliers reduce the
   binary half-index to five cases. The two small seed primes required in
   each case cannot both have suppliers beyond the ranked prefix. -/
theorem core45_eleven_ne_2894_of_two_large_nonseeds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ p ∣ 1 + 11 ^ n.factorization 11)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 2 → n.factorization 11 ≠ 2894 := by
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
  obtain ⟨r, q, p, z, _, _, _, hzE, _, _, hqBefore, _, hqDvd, _, hrWeight, hBudget⟩ :=
    core45_two_large_nonseeds_have_binary_and_eleven_suppliers h hS hm4 he4 hb hCore hCount hG hN
  have hzSeed : z ∣ Y := (Finset.mem_filter.mp hzE).2
  have hzFixed : z ∣ (1 + (11 : ℕ) ^ 2894) / 122 := by rw [← heEq]; exact hzSeed
  have hmHi := binary_exponent_le_8556_of_split_suppliers_at_2894 hrWeight hBudget hqBefore hqDvd hzFixed
  obtain ⟨_, hsCases, hsOld⟩ :=
    core45_binary_half_cases_at_2894_after_weight_cut h hS hm4 he4 hb hCore he hCount hG hmHi
  have hsGood : s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323 :=
    (by decide +kernel : ∀ k ∈ splitSupplierBinaryHalvesAt2894, k ≠ 3041 ∧ k ≠ 5147 ∧ k ≠ 5323)
      s hsCases
  have hK := (core45_small_seed_support_bounds_at_2894 h hS hm4 he4 hb hCore he hCount hG).2.1 hsGood
  change N.card ≤ K.card at hK
  have hK2 : 2 ≤ K.card := by rwa [hN] at hK
  have hSmall : S.card ≤ 12 := (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).1
  have hIndex := core45_binary_half_mem_at_2894 h hS hm4 he4 hb hCore he hCount hG
  have hsPrime : s.Prime := core45_binary_half_prime_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by rw [heEq]; decide +kernel
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hP11 : 11 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 11)
  have hPrime (x : ℕ) (hx : x ∈ S) : x.Prime :=
    (hP x (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1).1
  have hSeedData {x : ℕ} (hxSeed : x ∣ X ∨ x ∣ Y) :
      ∃ a t : ℕ, (a = 2 ∨ a = 11) ∧ t.Prime ∧ Odd t ∧
        ((a, t) ∈ seedIndicesBelow2764 ∨ (a = 11 ∧ t = 1447)) ∧ x ∣ a ^ (2 * t) + 1 := by
    rcases hxSeed with hxX | hxY
    · refine ⟨2, s, Or.inl rfl, hsPrime, hsOdd, Or.inl hsOld, ?_⟩
      rw [hmEq]
      exact hxX.trans (Nat.div_dvd_of_dvd h5)
    · refine ⟨11, 1447, Or.inr rfl, by norm_num, by decide, Or.inr ⟨rfl, rfl⟩, ?_⟩
      rw [Nat.add_comm]
      change x ∣ 1 + (11 : ℕ) ^ 2894
      rw [← heEq]
      exact hxY.trans (Nat.div_dvd_of_dvd h122)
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
        exact near_prefix_prime_not_dvd_eleven_at_2894 hxCat hxP
    have hUNo (x : ℕ) (hx : x ∈ U) := hNearNo x (hPrime x (hUS hx)) (hCat x hx)
    have hPlaces := small_seed_count_le_remaining_places hP hP11 E h5 h122 hUNo (by
      intro x hx hFactors hxSeed
      have hxNe : x ≠ c := by
        intro hxEq
        subst x
        have hNo := hNearNo c (hPrime c (Finset.mem_sdiff.mp hx).1) (Or.inl hc)
        exact hxSeed.elim hNo.1 hNo.2
      obtain ⟨a, t, hBase, htPrime, htOdd, hTag, hxRaw⟩ := hSeedData hxSeed
      exact core45_near_seed_shape_obstruction_at_2894 h hS hm4 he4 hb hCore hc hcDvd hxNe
        hTag hBase htPrime htOdd hxRaw hCount hUS hCat hx hFactors)
    change 2 * K.card ≤ (S \ U).card at hPlaces
    rw [Finset.card_sdiff_of_subset hUS, hUCard] at hPlaces
    omega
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
        exact far_prefix_prime_not_dvd_eleven_at_2894 (hCat x hx) (hPrime x (hUS hx))
    have hPlaces := small_seed_count_le_remaining_places hP hP11 E h5 h122 hUNo (by
      intro x hx hFactors hxSeed
      obtain ⟨a, t, hBase, htPrime, htOdd, hTag, hxRaw⟩ := hSeedData hxSeed
      have hFarTag : (a, t) ∈ seedIndicesBelow2764 ∨ (a, t) ∈ seedIndicesAt2894 := by
        rcases hTag with hOld | ⟨rfl, rfl⟩
        · exact Or.inl hOld
        · exact Or.inr (by decide +kernel)
      exact core45_far_seed_shape_obstruction_at_2894 h hS hm4 he4 hb hCore hAbsent
        hFarTag hBase htPrime htOdd hxRaw hUS hCat hx hFactors)
    change 2 * K.card ≤ (S \ U).card at hPlaces
    rw [Finset.card_sdiff_of_subset hUS, hUCard] at hPlaces
    omega

/-- With at most eighteen exterior primes, of which at most six are large,
   the two 45-prime cores require an eleven exponent of at least 2918. -/
theorem core45_eleven_exponent_ge_2918_at_most_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 2918 ≤ n.factorization 11 := by
  intro P T G hCount hG
  let N := G.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ p ∣ 1 + 11 ^ n.factorization 11)
  have heLo := core45_eleven_exponent_ge_2894_at_most_six_large h hS hm4 he4 hb hCore hCount hG
  by_contra! heHi
  have ht := core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  have htEq := eleven_half_index_eq_1447_of_lt_1459 ht (by omega) (by omega)
  have heEq : n.factorization 11 = 2894 := by omega
  obtain ⟨hNLo, hNHi⟩ := core45_two_or_three_large_nonseeds_at_six_large h hS hm4 he4 hb hCore hCount hG
  change 2 ≤ N.card at hNLo
  change N.card ≤ 3 at hNHi
  by_cases hN2 : N.card = 2
  · exact core45_eleven_ne_2894_of_two_large_nonseeds h hS hm4 he4 hb hCore hCount hG hN2 heEq
  · exact core45_eleven_ne_2894_of_three_large_nonseeds h hS hm4 he4 hb hCore hCount hG
      (by change N.card = 3; omega) heEq

#print axioms core45_eleven_ne_2894_of_two_large_nonseeds
#print axioms core45_eleven_exponent_ge_2918_at_most_six_large

end OMA.Erdos1052Z11Exclude2894TwoLargeNonseeds
