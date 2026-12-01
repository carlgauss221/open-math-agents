import Erdos1052Z11ExcludeWeight4036And4037At2362
import Erdos1052Z11FarTwoSeedBinaryWeightAt2362
import Erdos1052Z11SmallExteriorWeightAtThree
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeHeavySmallExteriorsAt2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleNonseedSeedCountsAt2362 (core45_single_large_nonseed_binary_halves_at_2362)
open OMA.Erdos1052Z11ExcludeWeight4036And4037At2362
  (core45_single_large_nonseed_weight_le_4035_at_2362_at_twenty
    core45_single_large_nonseed_small_weight_lower_at_2362)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight_le_528)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11SmallExteriorWeightAtThree (core45_small_subset_binary_weight_le_of_card_le_three)
open OMA.Erdos1052Z11FarPrefixSeedsThrough1294 (far_prefix_prime_not_dvd_binary_through_1294)
open OMA.Erdos1052Z11ElevenPrefixAt2362 (far_prefix_prime_not_dvd_eleven_at_2362)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 6400

/-- In the distant profile with two small seed divisors, there must be
three further small exteriors beyond the nine-prime prefix. Their
binary successor weights have a common lower bound of 90. -/
theorem core45_far_two_small_seeds_three_heavy_at_2362 {n b : ℕ}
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
    let w := fun p : ℕ => padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → K.card = 2 →
      T.card = 20 ∧ S.card = 14 ∧
      (∀ r ∈ N, 3995 ≤ w r ∧ w r ≤ 4035 ∧ (m / 2 = 2659 → 3999 ≤ w r)) ∧
      ∃ U ⊆ S, U.card = 9 ∧ (∑ p ∈ U, w p) ≤ 528 ∧
        (∀ p ∈ U, p ∈ farNinePrimeList) ∧ Disjoint U K ∧
        let R := S \ (U ∪ K)
        R.card = 3 ∧ (365 ≤ ∑ p ∈ R, w p) ∧ (∑ p ∈ R, w p) ≤ 405 ∧
          (m / 2 = 2659 → 369 ≤ ∑ p ∈ R, w p) ∧
          ∀ p ∈ R, 90 ≤ w p ∧ (m / 2 = 2659 → 94 ≤ w p) := by
  intro P T G S m e N X Y K w hCount hG hOne hK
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
    core45_far_nine_small_prefix_weight_le_528 h hS hm4 he4 hb hCore hAbsent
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
  let R := S \ V
  let W := ∑ p ∈ S, w p
  have hVS : V ⊆ S := Finset.union_subset hUS hKS
  have hRS : R ⊆ S := Finset.sdiff_subset
  have hVCard : V.card = 11 := by
    rw [show V = U ∪ K from rfl, Finset.card_union_of_disjoint hDisjoint, hUCard, hK]
  have hVW : (∑ p ∈ V, w p) ≤ 530 := by
    rw [show V = U ∪ K from rfl, Finset.sum_union hDisjoint, hKW]
    exact Nat.add_le_add_right hUW 2
  have hSplit : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hRSize : R.card = S.card - 11 := by
    rw [show R = S \ V from rfl, Finset.card_sdiff_of_subset hVS, hVCard]
  have hRHi : R.card ≤ 3 := by omega
  have hRBound := core45_small_subset_binary_weight_le_of_card_le_three
    h hS hm4 he4 hb hCore hRS hRHi
  change (∑ p ∈ R, w p) ≤ 126 * R.card + 27 ∧
    (R.card ≤ 2 → (∑ p ∈ R, w p) ≤ 126 * R.card + 23) at hRBound
  have hSmallLo := core45_single_large_nonseed_small_weight_lower_at_2362
    h hS hm4 he4 hb hCore he hCount hG hOne
  change 895 ≤ W ∧ (m / 2 = 2659 → 899 ≤ W) at hSmallLo
  have hSum : (∑ p ∈ R, w p) + (∑ p ∈ V, w p) = W := Finset.sum_sdiff hVS
  have hRLow : 365 ≤ ∑ p ∈ R, w p := by omega
  have hRExact : R.card = 3 := by omega
  have hRUpper : (∑ p ∈ R, w p) ≤ 405 := by omega
  have hR2659 (hs : m / 2 = 2659) : 369 ≤ ∑ p ∈ R, w p := by
    have hLower := hSmallLo.2 hs
    omega
  have hWUpper : W ≤ 935 := by omega
  have hNWeights (r : ℕ) (hr : r ∈ N) :
      3995 ≤ w r ∧ w r ≤ 4035 ∧ (m / 2 = 2659 → 3999 ≤ w r) := by
    have hrUpper := core45_single_large_nonseed_weight_le_4035_at_2362_at_twenty
      h hS hm4 he4 hb hCore he hCount hG hOne r hr
    obtain ⟨r', hrEq⟩ := Finset.card_eq_one.mp hOne
    have hr' : r = r' := Finset.mem_singleton.mp (hrEq ▸ hr)
    subst r'
    have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
    change m = W + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
    rw [hG, hOne, hrEq, Finset.sum_singleton] at hVal
    have hmLo : 5314 ≤ m := by omega
    exact ⟨by omega, hrUpper, fun hs => by omega⟩
  refine ⟨by omega, by omega, hNWeights, U, hUS, hUCard, hUW, hCatalog, hDisjoint,
    hRExact, hRLow, hRUpper, hR2659, ?_⟩
  intro p hp
  change p ∈ R at hp
  have hDSub : R.erase p ⊆ S := Finset.erase_subset _ _ |>.trans hRS
  have hDEq : (R.erase p).card = 2 := by
    rw [Finset.card_erase_of_mem hp, hRExact]
  have hDUpper := (core45_small_subset_binary_weight_le_of_card_le_three
    h hS hm4 he4 hb hCore hDSub (by omega)).2 (by omega)
  change (∑ x ∈ R.erase p, w x) ≤ 126 * (R.erase p).card + 23 at hDUpper
  have hDPlus := Finset.sum_erase_add (f := w) _ hp
  exact ⟨by omega, fun hs => by
    have hLower := hR2659 hs
    omega⟩

#print axioms core45_far_two_small_seeds_three_heavy_at_2362

end OMA.Erdos1052Z11FarThreeHeavySmallExteriorsAt2362
