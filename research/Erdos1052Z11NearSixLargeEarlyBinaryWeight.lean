import Erdos1052Z11NearBinaryIndexAt1138
import Erdos1052Z11Core45SixLargeSeedCases
import Erdos1052Z11SmallSeedPrimePacking
import Erdos1052Z11NearPrefixSeedsThrough1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixLargeEarlyBinaryWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1294 (binary_sophie_composite_blocks_through_1294)
open OMA.Erdos1052Z11NearPrefixSeedsThrough1294 (near_prefix_prime_not_dvd_binary_through_1294)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private two_le_support_card disjoint_support_of_coprime from Erdos1052Z11SmallSeedPrimePacking
open private near_eight_small_exterior_catalog from Erdos1052Z11NearBinaryIndexAt1138
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen
open private small_card_le_fourteen from Erdos1052Z11SixLargeAtTwentyExponents

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 1024

/-- Two composite binary blocks and at most three large binary seed primes
force a small prime divisor of the normalized binary seed. -/
theorem core45_small_binary_seed_prime_of_early_halves {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    T.card ≤ 20 → G.card = 6 → m / 2 ∈ binaryHalvesThrough1294 →
      ∃ x ∈ S, x ∣ (2 ^ m + 1) / 5 := by
  intro P T S G m hCount hG hs
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  let B := G.filter (fun p => p ∣ X)
  change m % 4 = 2 at hm4
  have hm : 2 * (m / 2) = m := by omega
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (hTP hp)).1
  have hBCard : B.card ≤ 3 := by
    rcases core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG with
      hCase | hCase | hCase | hCase
    all_goals exact hCase.1.le.trans (by decide)
  obtain ⟨a, d, hProduct, ha, hd, haComposite, hdComposite⟩ := binary_sophie_composite_blocks_through_1294 hs
  change a * d = (2 ^ (2 * (m / 2)) + 1) / 5 at hProduct
  rw [hm] at hProduct
  have hAD : a * d = X := hProduct
  have hXDvd : X ∣ ∏ p ∈ T, p :=
    (dvd_mul_right X Y).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hADvd : a ∣ X := hAD ▸ dvd_mul_right a d
  have hDDvd : d ∣ X := hAD ▸ dvd_mul_left d a
  change ∃ x ∈ S, x ∣ X
  let F := T.filter (fun p => p ∣ a)
  let H := T.filter (fun p => p ∣ d)
  have hOne : (1 : ℕ) ≤ 10 ^ 361 := by decide
  have hF : 2 ≤ F.card :=
    two_le_support_card hPrime (hADvd.trans hXDvd) (hOne.trans_lt ha) haComposite
  have hH : 2 ≤ H.card :=
    two_le_support_card hPrime (hDDvd.trans hXDvd) (hOne.trans_lt hd) hdComposite
  have hDisjoint : Disjoint F H :=
    disjoint_support_of_coprime hPrime (coprime_of_mul_dvd_prime_product hPrime (hAD.symm ▸ hXDvd))
  by_contra! hNone
  have hIntoB (p : ℕ) (hpT : p ∈ T) (hpX : p ∣ X) : p ∈ B := by
    have hpLarge : 10 ^ 45 < p :=
      lt_of_not_ge fun hpSmall => hNone p (Finset.mem_filter.mpr ⟨hpT, hpSmall⟩) hpX
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpLarge⟩, hpX⟩
  have hSub : F ∪ H ⊆ B := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpF | hpH
    · obtain ⟨hpT, hpA⟩ := Finset.mem_filter.mp hpF
      exact hIntoB p hpT (hpA.trans hADvd)
    · obtain ⟨hpT, hpD⟩ := Finset.mem_filter.mp hpH
      exact hIntoB p hpT (hpD.trans hDDvd)
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDisjoint] at hCard
  omega

/-- Two composite blocks with at most three large seed primes require
a small prime in the binary support, outside the eight-prime prefix. -/
theorem core45_near_six_large_small_binary_weight_le_1315_of_early_halves {n b c : ℕ}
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
    T.card ≤ 20 → G.card = 6 → m / 2 ∈ ({2657, 2659} : Finset ℕ) →
      (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1315 := by
  intro P T S G m hCount hG hs
  let X := (2 ^ m + 1) / 5
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  have hm : 2 * (m / 2) = m := by omega
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (hTP hp)).1
  have hsMem : m / 2 ∈ binaryHalvesThrough1294 :=
    (by decide +kernel : ∀ s ∈ ({2657, 2659} : Finset ℕ), s ∈ binaryHalvesThrough1294) _ hs
  have hSmallSeed : ∃ x ∈ S, x ∣ X :=
    core45_small_binary_seed_prime_of_early_halves h hS hm4 he4 hb hCore hCount hG hsMem
  obtain ⟨A, hAS, hACard, hCatalog, hAWeight⟩ :=
    near_eight_small_exterior_catalog h hS hm4 he4 hb hCore hc hcD hCount hG
  obtain ⟨x, hxS, hxDvd⟩ := hSmallSeed
  have hxNotA : x ∉ A := by
    intro hxA
    have hxNo := near_prefix_prime_not_dvd_binary_through_1294 (hCatalog x hxA) hsMem (hPrime x (hST hxS))
    rw [hm] at hxNo
    exact hxNo hxDvd
  have hxWeight : w x = 1 := by
    obtain ⟨hxPrime, hxTwo⟩ := hP x (hTP (hST hxS))
    exact binary_weight_of_even_seed hxPrime hxTwo (by omega : m % 2 = 0)
      (hxDvd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  let U := insert x A
  have hUS : U ⊆ S := Finset.insert_subset hxS hAS
  have hUCard : U.card = 9 := by rw [Finset.card_insert_of_notMem hxNotA, hACard]
  have hUWeight : (∑ p ∈ U, w p) ≤ 570 := by
    change (∑ p ∈ insert x A, w p) ≤ 570
    rw [Finset.sum_insert hxNotA, hxWeight]
    exact Nat.add_le_add_left hAWeight 1
  have hSCard : S.card ≤ 14 := small_card_le_fourteen hCount hG
  have hRestCard : (S \ U).card ≤ 5 := by
    have hCard := Finset.card_sdiff_add_card_eq_card hUS
    omega
  have hSmallWeight (p : ℕ) (hp : p ∈ S) : w p ≤ 149 :=
    binary_weight_le_of_bound (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2) (by decide +kernel)
  have hRestWeight : (∑ p ∈ S \ U, w p) ≤ (S \ U).card * 149 := calc
    _ ≤ ∑ _p ∈ S \ U, (149 : ℕ) :=
      Finset.sum_le_sum fun p hp => hSmallWeight p (Finset.mem_sdiff.mp hp).1
    _ = _ := by simp
  have hSum := Finset.sum_sdiff (f := w) hUS
  change (∑ p ∈ S \ U, w p) + (∑ p ∈ U, w p) = (∑ p ∈ S, w p) at hSum
  change (∑ p ∈ S, w p) ≤ 1315
  omega

#print axioms core45_small_binary_seed_prime_of_early_halves
#print axioms core45_near_six_large_small_binary_weight_le_1315_of_early_halves

end OMA.Erdos1052Z11NearSixLargeEarlyBinaryWeight
