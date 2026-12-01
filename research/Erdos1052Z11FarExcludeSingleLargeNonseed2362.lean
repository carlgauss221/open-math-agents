import Erdos1052Z11FarNineWeight361AtTwenty
import Erdos1052Z11FarOneSeedFourSmallWeightsAt2362
import Erdos1052Z11SingleLargeNonseedElevenLowerBound2362
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarExcludeSingleLargeNonseed2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleNonseedSeedCountsAt2362 (core45_single_large_nonseed_binary_halves_at_2362)
open OMA.Erdos1052Z11SingleLargeNonseedElevenLowerBound2362 (core45_single_large_nonseed_eleven_ge_2362)
open OMA.Erdos1052Z11ExcludeWeight4036And4037At2362 (core45_single_large_nonseed_small_weight_lower_at_2362)
open OMA.Erdos1052Z11FarNineWeight361AtTwenty (core45_far_nine_small_prefix_weight_le_361_at_twenty)
open OMA.Erdos1052Z11FarCloseTwoSmallSeedsAt2362 (core45_far_single_small_binary_seed_at_2362)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_small_subset_binary_weight_le)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarPrefixSeedsThrough1294 (far_prefix_prime_not_dvd_binary_through_1294)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 6400

/-- With six large exteriors and one large prime outside both seeds,
the distant profiles cannot attain eleven exponent 2362. -/
theorem core45_far_single_large_nonseed_eleven_ge_2366 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 2366 ≤ e := by
  intro P T G m e N hCount hG hOne
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  let w := fun p : ℕ => padicValNat 2 (p + 1)
  have hELo : 2362 ≤ e :=
    core45_single_large_nonseed_eleven_ge_2362 h hS hm4 he4 hb hCore hCount hG hOne
  change e % 4 = 2 at he4
  by_contra! hELt
  have he : n.factorization 11 = 2362 := by change e = 2362; omega
  change m % 4 = 2 at hm4
  obtain ⟨hK, _, hNoY⟩ := core45_far_single_small_binary_seed_at_2362
    h hS hm4 he4 hb hCore hAbsent he hCount hG hOne
  change K.card = 1 at hK
  obtain ⟨U, hUS, hUCard, hUW, hCatalog⟩ :=
    core45_far_nine_small_prefix_weight_le_361_at_twenty h hS hm4 he4 hb hCore hAbsent hCount hG
  change (∑ p ∈ U, w p) ≤ 361 at hUW
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have hHalves := core45_single_large_nonseed_binary_halves_at_2362 h hS hm4 he4 hb hCore he hCount hG hOne
  change m / 2 = 2657 ∨ m / 2 = 2659 at hHalves
  have hHalfTable : m / 2 ∈ binaryHalvesThrough1294 := by
    rcases hHalves with hm | hm <;> rw [hm] <;> decide +kernel
  have hmEq : 2 * (m / 2) = m := by omega
  have hKBinary (d : ℕ) (hd : d ∈ K) : d ∣ X :=
    (Finset.mem_filter.mp hd).2.resolve_right (hNoY d (hKS hd))
  have hDisjoint : Disjoint U K := by
    apply Finset.disjoint_left.mpr
    intro d hd hdK
    have hNoX := far_prefix_prime_not_dvd_binary_through_1294
      (hCatalog d hd) hHalfTable (hP d (hSP (hUS hd))).1
    rw [hmEq] at hNoX
    exact hNoX (hKBinary d hdK)
  have hKW : ∑ p ∈ K, w p = 1 := by
    rw [← hK, Finset.sum_congr rfl (g := fun _ => 1) ?_]
    · simp
    intro p hp
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hSP (hKS hp))
    exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0)
      ((hKBinary p hp).trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  let V := U ∪ K
  let R := S \ V
  have hVS : V ⊆ S := Finset.union_subset hUS hKS
  have hVCard : V.card = 10 := by
    rw [show V = U ∪ K from rfl, Finset.card_union_of_disjoint hDisjoint, hUCard, hK]
  have hSplit : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hRCard : R.card ≤ 4 := by
    rw [show R = S \ V from rfl, Finset.card_sdiff_of_subset hVS, hVCard]
    omega
  have hRUpper := core45_small_subset_binary_weight_le h hS hm4 he4 hb hCore
    (show R ⊆ S from Finset.sdiff_subset)
  change (∑ p ∈ R, w p) ≤ 126 * R.card + 28 at hRUpper
  have hSum : (∑ p ∈ R, w p) + (∑ p ∈ V, w p) = ∑ p ∈ S, w p := Finset.sum_sdiff hVS
  rw [show V = U ∪ K from rfl, Finset.sum_union hDisjoint, hKW] at hSum
  have hLower := (core45_single_large_nonseed_small_weight_lower_at_2362
    h hS hm4 he4 hb hCore he hCount hG hOne).1
  change 895 ≤ ∑ p ∈ S, w p at hLower
  omega

#print axioms core45_far_single_large_nonseed_eleven_ge_2366

end OMA.Erdos1052Z11FarExcludeSingleLargeNonseed2362
