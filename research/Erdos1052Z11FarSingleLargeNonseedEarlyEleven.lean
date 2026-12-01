import Erdos1052Z11SixLargeElevenWindowAtTwenty
import Erdos1052Z11NearSixLargeEarlyBinaryWeight
import Erdos1052Z11FarPrefixSeedsThrough1294
import Erdos1052Z11FarNineSmallPrefixWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSingleLargeNonseedEarlyEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11SixLargeSingleNonseedEarlyWindow (core45_six_large_single_nonseed_eleven_ge_2122)
open OMA.Erdos1052Z11SixLargeElevenWindowAtTwenty (core45_six_large_at_twenty_eleven_mem_sieve)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight
  (core45_far_six_large_small_binary_weight_le_1278 core45_far_small_subset_binary_weight_le)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11NearSixLargeEarlyBinaryWeight (core45_small_binary_seed_prime_of_early_halves)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11FarPrefixSeedsThrough1294 (far_prefix_prime_not_dvd_binary_through_1294)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private successorGapCheck impossible_of_gap_check from Erdos1052Z11LowElevenSuccessorWeight
open private checked_mixed_half_indices from Erdos1052Z11SixLargeMiddleElevenThreeNonseeds
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private small_card_le_fourteen from Erdos1052Z11SixLargeAtTwentyExponents

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 10000

private theorem checked_eleven_window :
    elevenSurvivors.filter (fun t => 1061 ≤ t ∧ t < 1181) = ({1061,1097} : Finset ℕ) := by
  decide +kernel

private theorem eleven_successor_weight_le_3798 {e y r d : ℕ}
    (he : e = 2122 ∨ e = 2194) (hy : 1 ≤ y) (hSeed : d * y = 1 + 11 ^ e)
    (hr : r ∣ y + 1) : padicValNat 2 (r + 1) ≤ 3798 := by
  by_contra! hWeight
  have hCheck : successorGapCheck e 3798 3794 = true := by
    rcases he with rfl | rfl <;> decide +kernel
  exact impossible_of_gap_check hCheck hy hSeed hr
    ((pow_dvd_pow 2 (show 3799 ≤ padicValNat 2 (r + 1) by omega)).trans pow_padicValNat_dvd)

/-- A distant profile with one large exterior outside both normalized seeds
forces eleven exponent at least 2362. -/
theorem core45_far_single_large_nonseed_eleven_ge_2362 {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 2362 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! heHi
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let s := m / 2
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have heLo : 2122 ≤ e := core45_six_large_single_nonseed_eleven_ge_2122 h hS hm4 he4 hb hCore
    hCount hG hOne
  have ht := core45_six_large_at_twenty_eleven_mem_sieve h hS hm4 he4 hb hCore
    hCount hG (by omega) (by omega)
  have htWindow : e / 2 ∈ elevenSurvivors.filter (fun t => 1061 ≤ t ∧ t < 1181) :=
    Finset.mem_filter.mpr ⟨ht, by omega⟩
  rw [checked_eleven_window] at htWindow
  simp only [Finset.mem_insert, Finset.mem_singleton] at htWindow
  have he : e = 2122 ∨ e = 2194 := by omega
  obtain ⟨r, hSingleton⟩ := Finset.card_eq_one.mp hOne
  have hrN : r ∈ N := hSingleton.symm ▸ Finset.mem_singleton_self r
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
  rw [hG, hOne, hSingleton, Finset.sum_singleton] at hVal
  have hW := core45_far_six_large_small_binary_weight_le_1278 h hS hm4 he4 hb hCore hAbsent hCount hG
  change (∑ p ∈ S, w p) ≤ 1278 at hW
  have hsLo : 2657 ≤ s := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hsEq : s = m / 2 := rfl
  obtain ⟨y, hyG, hyAfter, hDiv⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hrN
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hrPos := (hP r (hGP (Finset.mem_of_mem_filter _ hrN))).1.pos
  have hyPrime := (hP y (hGP hyG)).1
  have hyNoBinary := high_weight_nonseed_supplier_not_binary hm4 (by omega) hrPos hyPrime hDiv
    (show m / 4 + 6 ≤ w r by omega)
  have hySeed : y ∣ 1 + 11 ^ e := by
    by_contra hyNoEleven
    have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyG, hyNoBinary, hyNoEleven⟩
    have hyEq : y = r := Finset.mem_singleton.mp (hSingleton ▸ hyN)
    omega
  obtain ⟨d, hd⟩ := hySeed
  have hdY : d * y = 1 + 11 ^ e := by rw [hd, Nat.mul_comm]
  have hrW : w r ≤ 3798 := eleven_successor_weight_le_3798 he hyPrime.pos hdY hDiv
  have hsHi : s ≤ 2733 := by omega
  have hsMem := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore
    (show m ≤ 109630 by omega)).1
  have hsSmall : s ∈ nearEighteenBinaryHalfIndices.filter (fun i => decide (2657 ≤ i ∧ i ≤ 2733)) :=
    List.mem_filter.mpr ⟨hsMem, decide_eq_true ⟨hsLo, hsHi⟩⟩
  rw [checked_mixed_half_indices] at hsSmall
  have hsTable : s ∈ binaryHalvesThrough1294 :=
    of_decide_eq_true (List.all_eq_true.mp
      (by decide +kernel : ([2657,2659] : List ℕ).all (fun i => decide (i ∈ binaryHalvesThrough1294)) = true)
      s hsSmall)
  obtain ⟨x, hxS, hxX⟩ := core45_small_binary_seed_prime_of_early_halves h hS hm4 he4 hb hCore
    hCount hG hsTable
  obtain ⟨U, hUS, hUCard, hUW, hCatalog⟩ := core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore hAbsent
  change U ⊆ S at hUS
  have hXP : x ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxS).1).1
  obtain ⟨hxPrime, hxTwo⟩ := hP x hXP
  have hxOutside : x ∉ U := by
    intro hxU
    have hNo := far_prefix_prime_not_dvd_binary_through_1294 (hCatalog x hxU) hsTable hxPrime
    rw [show 2 * s = m by omega] at hNo
    exact hNo hxX
  have hxW : w x = 1 := binary_weight_of_even_seed hxPrime hxTwo (by omega : m % 2 = 0)
    (hxX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  let V := insert x U
  have hVS : V ⊆ S := Finset.insert_subset hxS hUS
  have hVCard : V.card = 10 := by rw [show V = insert x U from rfl, Finset.card_insert_of_notMem hxOutside, hUCard]
  have hVW : (∑ p ∈ V, w p) ≤ 568 := by
    rw [show V = insert x U from rfl, Finset.sum_insert hxOutside, hxW]
    exact Nat.add_le_add_left hUW 1
  have hR := core45_far_small_subset_binary_weight_le (U := S \ V) h hS hm4 he4 hb hCore hAbsent
    (show S \ V ⊆ S from Finset.sdiff_subset)
  change (∑ p ∈ S \ V, w p) ≤ 126 * (S \ V).card + 28 at hR
  rw [Finset.card_sdiff_of_subset hVS, hVCard] at hR
  have hSCard : S.card ≤ 14 := small_card_le_fourteen hCount hG
  have hTotal := Finset.sum_sdiff (f := w) hVS
  omega

#print axioms core45_far_single_large_nonseed_eleven_ge_2362

end OMA.Erdos1052Z11FarSingleLargeNonseedEarlyEleven
