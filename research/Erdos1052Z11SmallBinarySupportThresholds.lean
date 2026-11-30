import Erdos1052Z11SingleSophieValuationBounds
import Erdos1052Z11SmallBinarySupportUpper
import Erdos1052Z11SmallBinarySupportRows
import Erdos1052Z11SingleSophieEndpointCatalogs

namespace OMA.Erdos1052Z11SmallBinarySupportThresholds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleSophieValuationBounds
  (core45_small_binary_support_gt_of_sophie_checks core45_single_sophie_binary_catalog_mem)
open OMA.Erdos1052Z11SmallBinarySupportUpper
  (core45_far_small_binary_support_le_395 core45_near_small_binary_support_le_423)
open OMA.Erdos1052Z11SmallBinarySupportRows
  (farSmallBinarySupportRows nearSmallBinarySupportRows
   far_small_binary_support_row_of_mem near_small_binary_support_row_of_mem)
open OMA.Erdos1052Z11FarSmallExteriorProduct (core45_far_small_product_bounds)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_small_exterior_product_le_442)
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs
  (farFiveLargeHalfIndexPairs nearFiveLargeHalfIndexPairs
   core45_far_five_large_half_index_pair_mem core45_near_five_large_half_index_pair_mem)

open OMA.Erdos1052Z11SingleSophieEndpointCatalogs
  (farSingleSophieEndpointBinaryIndices nearSingleSophieEndpointBinaryIndices)

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 8500

private theorem exponent_lt_45_mul_card_of_small_product {U : Finset ℕ} {a : ℕ}
    (hU : ∀ p ∈ U, p ≤ 10 ^ 45) (ha : (10 : ℕ) ^ a < ∏ p ∈ U, p) :
    a < 45 * U.card := by
  have hCap : (∏ p ∈ U, p) ≤ ((10 : ℕ) ^ 45) ^ U.card :=
    Finset.prod_le_pow_card U id _ hU
  rw [← pow_mul] at hCap
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (10 : ℕ))).mp (ha.trans_le hCap)

/-- The table row for the actual binary index bounds the small binary support
product and hence the number of distinct primes in this support. -/
theorem core45_far_small_binary_support_threshold {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let s := m / 2
    let Q := T.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 18 → G.card ≤ 5 →
      ∃ k a, (s, k, a) ∈ farSmallBinarySupportRows ∧ 152 ≤ a ∧
        (3251 < s → 397 ≤ a) ∧
        10 ^ a < (∏ p ∈ S ∩ Q, p) ∧ a < 45 * (S ∩ Q).card := by
  dsimp only
  intro hCount hG
  have hs := (core45_single_sophie_binary_catalog_mem h hS hm4 he4 hb hCore hCount hG).1 hAbsent
  obtain ⟨k, a, hRow, ha, hLarge, hChecks⟩ :=
    far_small_binary_support_row_of_mem hs
  obtain ⟨_, _, _, _, hSmall⟩ :=
    core45_far_small_product_bounds h hS hm4 he4 hb hCore hAbsent hCount
  have hLower := core45_small_binary_support_gt_of_sophie_checks (M := 10 ^ 421) (A := 10 ^ a) (k := k)
    h hS hm4 he4 hb hCore (by decide +kernel) hChecks hCount hG hSmall
  exact ⟨k, a, hRow, ha, hLarge, hLower, exponent_lt_45_mul_card_of_small_product
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2) hLower⟩

/-- The table row for the actual binary index bounds the small binary support
product and hence the number of distinct primes in this support. -/
theorem core45_near_small_binary_support_threshold {n b c : ℕ}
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
    let s := m / 2
    let Q := T.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 18 → G.card ≤ 5 →
      ∃ k a, (s, k, a) ∈ nearSmallBinarySupportRows ∧ 131 ≤ a ∧
        (3389 < s → 425 ≤ a) ∧
        10 ^ a < (∏ p ∈ S ∩ Q, p) ∧ a < 45 * (S ∩ Q).card := by
  dsimp only
  intro hCount hG
  have hs := (core45_single_sophie_binary_catalog_mem h hS hm4 he4 hb hCore hCount hG).2 c hc hcD
  obtain ⟨k, a, hRow, ha, hLarge, hChecks⟩ :=
    near_small_binary_support_row_of_mem hs
  have hSmall := core45_near_small_exterior_product_le_442 h hS hm4 he4 hb hCore hc hcD hCount
  have hLower := core45_small_binary_support_gt_of_sophie_checks (M := 10 ^ 442) (A := 10 ^ a) (k := k)
    h hS hm4 he4 hb hCore (by decide +kernel) hChecks hCount hG hSmall
  exact ⟨k, a, hRow, ha, hLarge, hLower, exponent_lt_45_mul_card_of_small_product
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2) hLower⟩

/-- The largest previous binary indices are inconsistent with the
upper bound on the small binary support in this profile. -/
theorem core45_far_small_binary_endpoint_valuation_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n / 2 ∈ farSingleSophieEndpointBinaryIndices ∧
        padicValNat 2 n ≤ 6502 ∧ n.factorization 11 ≤ 15244 := by
  dsimp only
  intro hCount hG
  obtain ⟨_, a, _, _, hLarge, hLower, _⟩ :=
    core45_far_small_binary_support_threshold h hS hm4 he4 hb hCore hAbsent hCount hG
  have hUpper := core45_far_small_binary_support_le_395 h hS hm4 he4 hb hCore hAbsent hCount
  have hs : padicValNat 2 n / 2 ≤ 3251 := by
    by_contra! hHi
    have hPow : (10 : ℕ) ^ 397 ≤ 10 ^ a := Nat.pow_le_pow_right (by decide) (hLarge hHi)
    exact (hPow.trans_lt hLower).not_ge (hUpper.trans (by decide +kernel : (10 : ℕ) ^ 395 ≤ 10 ^ 397))
  have hPair := core45_far_five_large_half_index_pair_mem h hS hm4 he4 hb hCore hAbsent hCount hG
  rw [farFiveLargeHalfIndexPairs, Finset.mem_filter, Finset.mem_product] at hPair
  have hUpEleven := hPair.2.2
  have hsMem : padicValNat 2 n / 2 ∈ farSingleSophieEndpointBinaryIndices := by
    rw [farSingleSophieEndpointBinaryIndices, Finset.mem_filter]
    exact ⟨hPair.1.1, hs⟩
  exact ⟨hsMem, by omega, by omega⟩

/-- The largest previous binary indices are inconsistent with the
upper bound on the small binary support in this profile. -/
theorem core45_near_small_binary_endpoint_valuation_bounds {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n / 2 ∈ nearSingleSophieEndpointBinaryIndices ∧
        padicValNat 2 n ≤ 6778 ∧ n.factorization 11 ≤ 15864 := by
  dsimp only
  intro hCount hG
  obtain ⟨_, a, _, _, hLarge, hLower, _⟩ :=
    core45_near_small_binary_support_threshold h hS hm4 he4 hb hCore hc hcD hCount hG
  have hUpper := core45_near_small_binary_support_le_423 h hS hm4 he4 hb hCore hc hcD hCount
  have hs : padicValNat 2 n / 2 ≤ 3389 := by
    by_contra! hHi
    have hPow : (10 : ℕ) ^ 425 ≤ 10 ^ a := Nat.pow_le_pow_right (by decide) (hLarge hHi)
    exact (hPow.trans_lt hLower).not_ge (hUpper.trans (by decide +kernel : (10 : ℕ) ^ 423 ≤ 10 ^ 425))
  have hPair := core45_near_five_large_half_index_pair_mem h hS hm4 he4 hb hCore hc hcD hCount hG
  rw [nearFiveLargeHalfIndexPairs, Finset.mem_filter, Finset.mem_product] at hPair
  have hUpEleven := hPair.2.2
  have hsMem : padicValNat 2 n / 2 ∈ nearSingleSophieEndpointBinaryIndices := by
    rw [nearSingleSophieEndpointBinaryIndices, Finset.mem_filter]
    exact ⟨hPair.1.1, hs⟩
  exact ⟨hsMem, by omega, by omega⟩

/-- Both close-prime profiles in the five-large window have these ceilings. -/
theorem core45_five_large_small_binary_endpoint_valuation_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n ≤ 6778 ∧ n.factorization 11 ≤ 15864 := by
  dsimp only
  intro hCount hG
  by_cases hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n
  · obtain ⟨_, hm, he⟩ := core45_far_small_binary_endpoint_valuation_bounds
      h hS hm4 he4 hb hCore hAbsent hCount hG
    exact ⟨hm.trans (by decide), he.trans (by decide)⟩
  · push Not at hAbsent
    obtain ⟨c, hc, hcD⟩ := hAbsent
    exact (core45_near_small_binary_endpoint_valuation_bounds h hS hm4 he4 hb hCore
      hc hcD hCount hG).2

#print axioms core45_far_small_binary_support_threshold
#print axioms core45_near_small_binary_support_threshold
#print axioms core45_far_small_binary_endpoint_valuation_bounds
#print axioms core45_near_small_binary_endpoint_valuation_bounds
#print axioms core45_five_large_small_binary_endpoint_valuation_bounds

end OMA.Erdos1052Z11SmallBinarySupportThresholds
