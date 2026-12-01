import Erdos1052Z11NearThreeSmallSeedsAt2362
import Erdos1052Z11ExcludeWeight4036And4037At2362
import Erdos1052Z11SmallExteriorWeightAtThree
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeedFreeTenWeightAt2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleNonseedSeedCountsAt2362 (core45_single_large_nonseed_small_seed_counts_at_2362)
open OMA.Erdos1052Z11NearThreeSmallSeedsAt2362 (core45_single_large_nonseed_two_small_seeds_at_2362)
open OMA.Erdos1052Z11ExcludeWeight4036And4037At2362 (core45_single_large_nonseed_small_weight_lower_at_2362)
open OMA.Erdos1052Z11SmallExteriorWeightAtThree (core45_small_subset_binary_weight_le_of_card_le_three)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 6400

/-- At exponent 2362 ten small exteriors avoiding both seeds must have weight at least 489. -/
theorem core45_seed_free_ten_weight_ge_489_at_2362 {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → U ⊆ S → U.card = 10 → Disjoint U K →
      489 ≤ ∑ p ∈ U, padicValNat 2 (p + 1) := by
  intro P T S G m e N K hCount hG hOne hUS hUCard hDisjoint
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨_, hKLo, _⟩ := core45_single_large_nonseed_small_seed_counts_at_2362
    h hS hm4 he4 hb hCore he hCount hG hOne
  change (S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)).card + 1 ≤ K.card at hKLo
  have hKHi : K.card ≤ 2 := (core45_single_large_nonseed_two_small_seeds_at_2362
    h hS hm4 he4 hb hCore he hCount hG hOne).1
  change e = 2362 at he
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have h122 : 122 ∣ 1 + 11 ^ e := by rw [he]; decide +kernel
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hKW : ∑ p ∈ K, w p = K.card := by
    rw [Finset.sum_congr rfl (g := fun _ => 1) ?_]
    · simp
    intro p hpK
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hSP (hKS hpK))
    rcases (Finset.mem_filter.mp hpK).2 with hX | hY
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0)
        (hX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0)
        (by simpa only [Nat.add_comm] using hY.trans (Nat.div_dvd_of_dvd h122))
  let R := S \ (U ∪ K)
  have hUK : U ∪ K ⊆ S := Finset.union_subset hUS hKS
  have hSCard : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hRCard : R.card + (10 + K.card) = S.card := by
    have hSplit := Finset.card_sdiff_add_card_eq_card hUK
    rwa [Finset.card_union_of_disjoint hDisjoint, hUCard] at hSplit
  have hRHi : R.card ≤ 3 := by omega
  obtain ⟨hRWeight, hRPair⟩ := core45_small_subset_binary_weight_le_of_card_le_three
    h hS hm4 he4 hb hCore (show R ⊆ S from Finset.sdiff_subset) hRHi
  change (∑ p ∈ R, w p) ≤ 126 * R.card + 27 at hRWeight
  change R.card ≤ 2 → (∑ p ∈ R, w p) ≤ 126 * R.card + 23 at hRPair
  have hSum : (∑ p ∈ R, w p) + (∑ p ∈ U ∪ K, w p) = ∑ p ∈ S, w p := Finset.sum_sdiff hUK
  rw [Finset.sum_union hDisjoint, hKW] at hSum
  have hSmallLo := (core45_single_large_nonseed_small_weight_lower_at_2362
    h hS hm4 he4 hb hCore he hCount hG hOne).1
  change 895 ≤ ∑ p ∈ S, w p at hSmallLo
  change 489 ≤ ∑ p ∈ U, w p
  by_cases hFew : R.card ≤ 2
  · have hBound := hRPair hFew
    omega
  · omega

#print axioms core45_seed_free_ten_weight_ge_489_at_2362

end OMA.Erdos1052Z11SeedFreeTenWeightAt2362
