import Erdos1052Z11FarSingleLargeNonseedEarlyEleven
import Erdos1052Z11NearPrefixSeedsThrough1294
import Erdos1052Z11FarSixLargeSmallBinaryWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSingleLargeNonseedEarlyEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11SixLargeSingleNonseedEarlyWindow (core45_six_large_single_nonseed_eleven_ge_2122)
open OMA.Erdos1052Z11SixLargeElevenWindowAtTwenty (core45_six_large_at_twenty_eleven_mem_sieve)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight
  (core45_small_subset_binary_weight_le)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11NearSixLargeEarlyBinaryWeight (core45_small_binary_seed_prime_of_early_halves)
open OMA.Erdos1052Z11NearPrefixSeedsThrough1294 (near_prefix_prime_not_dvd_binary_through_1294)
open OMA.Erdos1052Z11FarSingleLargeNonseedEarlyEleven (core45_far_single_large_nonseed_eleven_ge_2362)
open private near_eight_small_exterior_catalog from Erdos1052Z11NearBinaryIndexAt1138
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private successorGapCheck impossible_of_gap_check from Erdos1052Z11LowElevenSuccessorWeight
open private eleven_successor_weight_le_3798 from Erdos1052Z11FarSingleLargeNonseedEarlyEleven
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private small_card_le_fourteen from Erdos1052Z11SixLargeAtTwentyExponents

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 10000

/-- A close eight-prime prefix bounds the small successor weight. A small
binary seed divisor outside the prefix gives a sharper bound. -/
theorem core45_near_six_large_small_weight_bounds {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 →
      (∑ p ∈ S, w p) ≤ 1353 ∧
      (m / 2 ∈ binaryHalvesThrough1294 → (∑ p ∈ S, w p) ≤ 1228) := by
  intro P T S G m w hCount hG
  let X := (2 ^ m + 1) / 5
  let s := m / 2
  change m % 4 = 2 at hm4
  obtain ⟨U, hUS, hUCard, hCatalog, hUW⟩ :=
    near_eight_small_exterior_catalog h hS hm4 he4 hb hCore hc hcD hCount hG
  change U ⊆ S at hUS
  have hSCard : S.card ≤ 14 := small_card_le_fourteen hCount hG
  have hBaseTail := core45_small_subset_binary_weight_le (U := S \ U) h hS hm4 he4 hb hCore
    (show S \ U ⊆ S from Finset.sdiff_subset)
  change (∑ p ∈ S \ U, w p) ≤ 126 * (S \ U).card + 28 at hBaseTail
  rw [Finset.card_sdiff_of_subset hUS, hUCard] at hBaseTail
  have hBaseSum := Finset.sum_sdiff (f := w) hUS
  change (∑ p ∈ U, w p) ≤ 569 at hUW
  have hW : (∑ p ∈ S, w p) ≤ 1353 := by omega
  refine ⟨hW, ?_⟩
  intro hsTable
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hsEq : s = m / 2 := rfl
  obtain ⟨x, hxS, hxX⟩ := core45_small_binary_seed_prime_of_early_halves h hS hm4 he4 hb hCore
    hCount hG hsTable
  have hXP : x ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxS).1).1
  obtain ⟨hxPrime, hxTwo⟩ := hP x hXP
  have hxOutside : x ∉ U := by
    intro hxU
    have hNo := near_prefix_prime_not_dvd_binary_through_1294 (hCatalog x hxU) hsTable hxPrime
    rw [show 2 * s = m by omega] at hNo
    exact hNo hxX
  have hxW : w x = 1 := binary_weight_of_even_seed hxPrime hxTwo (by omega : m % 2 = 0)
    (hxX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  let V := insert x U
  have hVS : V ⊆ S := Finset.insert_subset hxS hUS
  have hVCard : V.card = 9 := by rw [show V = insert x U from rfl, Finset.card_insert_of_notMem hxOutside, hUCard]
  have hVW : (∑ p ∈ V, w p) ≤ 570 := by
    rw [show V = insert x U from rfl, Finset.sum_insert hxOutside, hxW]
    exact Nat.add_le_add_left hUW 1
  have hR := core45_small_subset_binary_weight_le (U := S \ V) h hS hm4 he4 hb hCore
    (show S \ V ⊆ S from Finset.sdiff_subset)
  change (∑ p ∈ S \ V, w p) ≤ 126 * (S \ V).card + 28 at hR
  rw [Finset.card_sdiff_of_subset hVS, hVCard] at hR
  have hTotal := Finset.sum_sdiff (f := w) hVS
  omega

/-- In the two early eleven cases, the unique large prime outside both
seeds forces a short binary index and a lower bound on the small weight. -/
theorem core45_near_single_large_nonseed_early_weight {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → (e = 2122 ∨ e = 2194) →
      (m / 2 = 2657 ∨ m / 2 = 2659) ∧
      (if e = 2122 then 1258 else 1132) ≤ (∑ p ∈ S, padicValNat 2 (p + 1)) := by
  intro P T S G m e N hCount hG hOne he
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let s := m / 2
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨r, hSingleton⟩ := Finset.card_eq_one.mp hOne
  have hrN : r ∈ N := hSingleton.symm ▸ Finset.mem_singleton_self r
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
  rw [hG, hOne, hSingleton, Finset.sum_singleton] at hVal
  have hW := (core45_near_six_large_small_weight_bounds h hS hm4 he4 hb hCore hc hcD hCount hG).1
  change (∑ p ∈ S, w p) ≤ 1353 at hW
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
  have hsHi : s ≤ 2767 := by omega
  have hsMem := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore
    (show m ≤ 109630 by omega)).1
  have hsSmall : s ∈ nearEighteenBinaryHalfIndices.filter (fun i => decide (2657 ≤ i ∧ i ≤ 2767)) :=
    List.mem_filter.mpr ⟨hsMem, decide_eq_true ⟨hsLo, hsHi⟩⟩
  rw [show nearEighteenBinaryHalfIndices.filter (fun i => decide (2657 ≤ i ∧ i ≤ 2767)) =
    [2657,2659] by decide +kernel] at hsSmall
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsSmall
  refine ⟨hsSmall, ?_⟩
  change (if e = 2122 then 1258 else 1132) ≤ (∑ p ∈ S, w p)
  split
  · rename_i heEq
    have hrW' : w r ≤ 3672 := by
      by_contra! hWeight
      have hCheck : successorGapCheck e 3672 3671 = true := by rw [heEq]; decide +kernel
      exact impossible_of_gap_check hCheck hyPrime.pos hdY hDiv
        ((pow_dvd_pow 2 (show 3673 ≤ w r by omega)).trans pow_padicValNat_dvd)
    omega
  · omega

/-- One large prime outside both seeds forces an impossible binary weight
at eleven exponent 2122 in a close profile. -/
theorem core45_near_single_large_nonseed_eleven_ne_2122 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e ≠ 2122 := by
  intro P T G m e N hCount hG hOne he
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let s := m / 2
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hsSmall, hLower⟩ := core45_near_single_large_nonseed_early_weight
    h hS hm4 he4 hb hCore hc hcD hCount hG hOne (Or.inl he)
  change (if e = 2122 then 1258 else 1132) ≤ (∑ p ∈ S, w p) at hLower
  rw [if_pos he] at hLower
  have hsTable : s ∈ binaryHalvesThrough1294 := by
    change s = 2657 ∨ s = 2659 at hsSmall
    rcases hsSmall with hEq | hEq <;> rw [hEq] <;> decide +kernel
  have hUpper := (core45_near_six_large_small_weight_bounds h hS hm4 he4 hb hCore hc hcD
    hCount hG).2 hsTable
  change (∑ p ∈ S, w p) ≤ 1228 at hUpper
  omega

/-- In either profile, one large prime outside both seeds forces eleven
exponent at least 2194. -/
theorem core45_single_large_nonseed_eleven_ge_2194 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 2194 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c,hc,hcD⟩ := hNear
    by_contra! heHi
    have heLo : 2122 ≤ e := core45_six_large_single_nonseed_eleven_ge_2122 h hS hm4 he4 hb hCore
      hCount hG hOne
    have ht := core45_six_large_at_twenty_eleven_mem_sieve h hS hm4 he4 hb hCore
      hCount hG (by omega) (by omega)
    have htWindow : e / 2 ∈ elevenSurvivors.filter (fun t => 1061 ≤ t ∧ t < 1097) :=
      Finset.mem_filter.mpr ⟨ht, by omega⟩
    rw [show elevenSurvivors.filter (fun t => 1061 ≤ t ∧ t < 1097) = {1061} by decide +kernel] at htWindow
    have htEq := Finset.mem_singleton.mp htWindow
    change e % 4 = 2 at he4
    exact core45_near_single_large_nonseed_eleven_ne_2122 h hS hm4 he4 hb hCore hc hcD
      hCount hG hOne (by omega)
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
    exact (by decide : 2194 ≤ 2362).trans
      (core45_far_single_large_nonseed_eleven_ge_2362 h hS hm4 he4 hb hCore hAbsent hCount hG hOne)

#print axioms core45_near_six_large_small_weight_bounds
#print axioms core45_near_single_large_nonseed_early_weight
#print axioms core45_near_single_large_nonseed_eleven_ne_2122
#print axioms core45_single_large_nonseed_eleven_ge_2194

end OMA.Erdos1052Z11NearSingleLargeNonseedEarlyEleven
