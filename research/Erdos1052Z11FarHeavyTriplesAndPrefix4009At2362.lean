import Erdos1052Z11FarExcludeTerminalWeights4009At2362
import Erdos1052Z11FarHeavyTriples4018
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarHeavyTriplesAndPrefix4009At2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarThreeHeavySmallExteriorsAt2362 (core45_far_two_small_seeds_three_heavy_at_2362)
open OMA.Erdos1052Z11FarThreeHeavyCatalogAt2362 (core45_small_exterior_weight_catalog_cases)
open OMA.Erdos1052Z11FarExcludeTerminalWeights4009At2362 (core45_far_two_small_seed_terminal_weight_le_4008_at_2362)
open OMA.Erdos1052Z11FarHeavyTriples4018
  (farHeavyNine4018 farHeavyTriples4018 high_small_mem_far_heavy_nine4018 far_heavy_nine4018_pure_shape)
open OMA.Erdos1052Z11SmallExteriorWeightAtThree (core45_small_subset_binary_weight_le_of_card_le_three)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option exponentiation.threshold 6400

/-- The improved terminal bound restricts the three small exteriors outside
the prefix and seed factors to nine triples, and gives a lower bound on the prefix weight. -/
theorem core45_far_two_small_seed_heavy_triples_and_prefix_at_2362 {n b : ℕ}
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
      ∃ U ⊆ S, U.card = 9 ∧ (∀ p ∈ U, p ∈ farNinePrimeList) ∧ Disjoint U K ∧
        (515 ≤ ∑ p ∈ U, w p) ∧ (m / 2 = 2659 → 519 ≤ ∑ p ∈ U, w p) ∧
        let R := S \ (U ∪ K)
        R ∈ farHeavyTriples4018 392 ∧ (m / 2 = 2659 → R ∈ farHeavyTriples4018 396) ∧
          ∀ p ∈ R, p + 1 = 2 ^ padicValNat 2 (p + 1) * 11 ^ padicValNat 11 (p + 1) := by
  intro P T G S m e N X Y K w hCount hG hOne hK
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨_, _, _, U, hUS, hUCount, hUWeight, hUCatalog, hDisjoint, hRCount, _, hRMax, _, hMin⟩ :=
    core45_far_two_small_seeds_three_heavy_at_2362 h hS hm4 he4 hb hCore hAbsent he hCount hG hOne hK
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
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
  let R := S \ (U ∪ K)
  change R.card = 3 at hRCount
  change (∑ p ∈ R, w p) ≤ 405 at hRMax
  have hRS : R ⊆ S := Finset.sdiff_subset
  have hUnionWeight : (∑ p ∈ U ∪ K, w p) ≤ 530 := by
    rw [Finset.sum_union hDisjoint, hKW]
    exact Nat.add_le_add_right hUWeight _
  have hSum : (∑ p ∈ R, w p) + (∑ p ∈ U ∪ K, w p) = ∑ p ∈ S, w p :=
    Finset.sum_sdiff (Finset.union_subset hUS hKS)
  obtain ⟨hWLow, hWHigh⟩ := (core45_far_two_small_seed_terminal_weight_le_4008_at_2362
    h hS hm4 he4 hb hCore hAbsent he hCount hG hOne hK).2
  change 922 ≤ ∑ p ∈ S, w p at hWLow
  change m / 2 = 2659 → 926 ≤ ∑ p ∈ S, w p at hWHigh
  have hRLow : 392 ≤ ∑ p ∈ R, w p := by omega
  have hRHigh (hs : m / 2 = 2659) : 396 ≤ ∑ p ∈ R, w p := by
    have hs' := hWHigh hs
    omega
  have hRNine : R ⊆ farHeavyNine4018 := by
    intro p hp
    have hErase : (R.erase p).card = 2 := by rw [Finset.card_erase_of_mem hp, hRCount]
    have hEraseS : R.erase p ⊆ S := (Finset.erase_subset _ _).trans hRS
    have hPair := (core45_small_subset_binary_weight_le_of_card_le_three
      h hS hm4 he4 hb hCore hEraseS (by omega)).2 (by omega)
    change (∑ x ∈ R.erase p, w x) ≤ 126 * (R.erase p).card + 23 at hPair
    have hAdd := Finset.sum_erase_add (f := w) _ hp
    have hw : 108 ≤ w p := by omega
    have hpCatalog := (core45_small_exterior_weight_catalog_cases h hS hm4 he4 hb hCore
      (hRS hp) (show 90 ≤ w p by omega)).1
    exact high_small_mem_far_heavy_nine4018 hpCatalog hw
  have hTriplet : R ∈ farHeavyNine4018.powersetCard 3 := Finset.mem_powersetCard.mpr ⟨hRNine, hRCount⟩
  have hSumExact : (∑ p ∈ R, w p) + ((∑ p ∈ U, w p) + 2) = ∑ p ∈ S, w p := by
    rw [Finset.sum_union hDisjoint, hKW] at hSum
    exact hSum
  have hULow : 515 ≤ ∑ p ∈ U, w p := by omega
  have hUHigh (hs : m / 2 = 2659) : 519 ≤ ∑ p ∈ U, w p := by
    have hs' := hWHigh hs
    omega
  exact ⟨U, hUS, hUCount, hUCatalog, hDisjoint, hULow, hUHigh,
    Finset.mem_filter.mpr ⟨hTriplet, hRLow⟩,
    fun hs => Finset.mem_filter.mpr ⟨hTriplet, hRHigh hs⟩,
    fun _ hp => far_heavy_nine4018_pure_shape (hRNine hp)⟩

theorem far_heavy_triples_after_4009_card :
    (farHeavyTriples4018 392).card = 9 ∧ (farHeavyTriples4018 396).card = 6 := by
  decide +kernel

#print axioms core45_far_two_small_seed_heavy_triples_and_prefix_at_2362
#print axioms far_heavy_triples_after_4009_card

end OMA.Erdos1052Z11FarHeavyTriplesAndPrefix4009At2362
