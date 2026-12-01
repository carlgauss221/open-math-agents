import Erdos1052Z11SingleNonseedSeedCountsAt2362
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTwoSeedBinaryWeightAt2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleNonseedSeedCountsAt2362 (core45_single_large_nonseed_binary_halves_at_2362)
open OMA.Erdos1052Z11SingleLargeNonseedAt2362AtTwenty (core45_single_large_nonseed_at_2362_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_small_subset_binary_weight_le)
open OMA.Erdos1052Z11FarPrefixSeedsThrough1294 (far_prefix_prime_not_dvd_binary_through_1294)
open OMA.Erdos1052Z11ElevenPrefixAt2362 (far_prefix_prime_not_dvd_eleven_at_2362)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private small_card_le_fourteen from Erdos1052Z11SixLargeAtTwentyExponents

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 6400

/-- With two small seed divisors at exponent 2362, a distant profile has
small binary successor weight at most 975. This bounds the weight of its
unique large exterior outside both seeds from below. -/
theorem core45_far_two_small_seed_binary_weight_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → K.card = 2 →
      ∃ r, N = {r} ∧ 3955 ≤ padicValNat 2 (r + 1) ∧ padicValNat 2 (r + 1) ≤ 4086 ∧
        (m / 2 = 2659 → 3959 ≤ padicValNat 2 (r + 1)) ∧
        ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y := by
  intro P T G S m e N X Y K hCount hG hOne hK
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hs := core45_single_large_nonseed_binary_halves_at_2362 h hS hm4 he4 hb hCore he hCount hG hOne
  change m / 2 = 2657 ∨ m / 2 = 2659 at hs
  have hmEq : 2 * (m / 2) = m := by omega
  have hsTable : m / 2 ∈ binaryHalvesThrough1294 := by
    rcases hs with hi | hi <;> rw [hi] <;> decide +kernel
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hKS : K ⊆ S := Finset.filter_subset _ _
  obtain ⟨U, hUS, hUCard, hUW, hCatalog⟩ :=
    core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore hAbsent
  have hDisjoint : Disjoint U K := by
    refine Finset.disjoint_left.mpr fun p hpU hpK => ?_
    rcases (Finset.mem_filter.mp hpK).2 with hpX | hpY
    · have hNoX := far_prefix_prime_not_dvd_binary_through_1294 (hCatalog p hpU) hsTable
        (hP p (hSP (hUS hpU))).1
      rw [hmEq] at hNoX
      exact hNoX hpX
    · apply far_prefix_prime_not_dvd_eleven_at_2362 (hCatalog p hpU)
      change p ∣ (1 + 11 ^ n.factorization 11) / 122 at hpY
      rwa [he] at hpY
  have h122 : 122 ∣ 1 + 11 ^ e := by
    change 122 ∣ 1 + 11 ^ n.factorization 11
    rw [he]
    decide +kernel
  have hKW : ∑ p ∈ K, w p = 2 := by
    rw [← hK, Finset.sum_congr rfl (g := fun _ => 1) ?_]
    · simp
    intro p hpK
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hSP (hKS hpK))
    rcases (Finset.mem_filter.mp hpK).2 with hpX | hpY
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0)
        (hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
    · have hpRaw : p ∣ 1 + 11 ^ e := hpY.trans (Nat.div_dvd_of_dvd h122)
      rw [Nat.add_comm 1] at hpRaw
      exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0) hpRaw
  let V := U ∪ K
  have hVS : V ⊆ S := Finset.union_subset hUS hKS
  have hVCard : V.card = 11 := by
    rw [show V = U ∪ K from rfl, Finset.card_union_of_disjoint hDisjoint, hUCard, hK]
  have hVW : (∑ p ∈ V, w p) ≤ 569 := by
    rw [show V = U ∪ K from rfl, Finset.sum_union hDisjoint, hKW]
    exact Nat.add_le_add_right hUW 2
  have hRestCard : (S \ V).card ≤ 3 := by
    have hSCard : S.card ≤ 14 := small_card_le_fourteen hCount hG
    rw [Finset.card_sdiff_of_subset hVS, hVCard]
    omega
  have hRest := core45_small_subset_binary_weight_le (U := S \ V) h hS hm4 he4 hb hCore
    (show S \ V ⊆ S from Finset.sdiff_subset)
  change (∑ p ∈ S \ V, w p) ≤ 126 * (S \ V).card + 28 at hRest
  have hSmall : (∑ p ∈ S, w p) ≤ 975 := by
    have hSum := Finset.sum_sdiff (f := w) hVS
    omega
  obtain ⟨r, hSingleton, hrHi, y, hyG, hrLt, hrDvd, hyY⟩ :=
    core45_single_large_nonseed_at_2362_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
  change N = {r} at hSingleton
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
  rw [hG, hOne, hSingleton, Finset.sum_singleton] at hVal
  refine ⟨r, hSingleton, ?_, hrHi, ?_, y, hyG, hrLt, hrDvd, hyY⟩
  · change 3955 ≤ w r
    omega
  · intro h2659
    change 3959 ≤ w r
    omega

#print axioms core45_far_two_small_seed_binary_weight_at_2362

end OMA.Erdos1052Z11FarTwoSeedBinaryWeightAt2362
