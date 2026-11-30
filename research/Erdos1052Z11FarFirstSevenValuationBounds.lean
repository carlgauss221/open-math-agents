import Erdos1052Z11PrimeBinarySeedOrder
import Erdos1052Z11FarSevenBinaryOrderChecks
import Erdos1052Z11FarSevenSmallBinaryProduct
import Erdos1052Z11FarFourBinaryIndexCatalogs
import Erdos1052Z11SmallBinarySupportThresholds

namespace OMA.Erdos1052Z11FarFirstSevenValuationBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11FarSevenExteriorCandidates (farSevenExteriorCandidates)
open OMA.Erdos1052Z11FarSevenBinaryOrderChecks
  (far_seven_binary_order_check far_endpoint_binary_index_prime_of_mem)
open OMA.Erdos1052Z11FarSevenSmallBinaryProduct (core45_far_small_binary_support_le_238)
open OMA.Erdos1052Z11FarFourBinaryIndexCatalogs (farSingleSophieFourBinaryIndices)
open OMA.Erdos1052Z11SmallBinarySupportRows (farSmallBinarySupportRows)
open OMA.Erdos1052Z11SmallBinarySupportThresholds
  (core45_far_small_binary_support_threshold core45_far_small_binary_endpoint_valuation_bounds)
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs
  (farFiveLargeHalfIndexPairs core45_far_five_large_half_index_pair_mem)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 8500

/-- The first seven far exteriors are excluded from the binary support by
their orders. The two next exteriors and at most four other small primes
bound the product of the small binary support. -/
theorem core45_far_small_binary_support_le_238_of_five_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
    T.card ≤ 18 → G.card ≤ 5 → (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 238 := by
  dsimp only
  intro hCount hG
  have hs := (core45_far_small_binary_endpoint_valuation_bounds
    h hS hm4 he4 hb hCore hAbsent hCount hG).1
  obtain ⟨hsPrime, hsOdd⟩ := far_endpoint_binary_index_prime_of_mem hs
  have hmEq : 2 * (padicValNat 2 n / 2) = padicValNat 2 n := by omega
  have hNo (p : ℕ) (hp : p ∈ farSevenExteriorCandidates b) (hpPrime : p.Prime) :
      ¬ p ∣ 2 ^ padicValNat 2 n + 1 := by
    intro hpDvd
    obtain ⟨hpLo, hOrder⟩ := far_seven_binary_order_check hb hs hp
    exact hOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed hpPrime hpLo hsPrime hsOdd
      (by simpa only [hmEq] using hpDvd))
  exact core45_far_small_binary_support_le_238 h hS hm4 he4 hb hCore hAbsent hNo hCount

/-- In the far five-large window only four binary half-indices remain, with
the corresponding upper valuation bounds on the original number. -/
theorem core45_far_first_seven_valuation_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n / 2 ∈ farSingleSophieFourBinaryIndices ∧
        padicValNat 2 n ≤ 5318 ∧ n.factorization 11 ≤ 13190 := by
  dsimp only
  intro hCount hG
  have hs : padicValNat 2 n / 2 ≤ 2659 := by
    by_contra! hsHigh
    have hUpper := core45_far_small_binary_support_le_238_of_five_large
      h hS hm4 he4 hb hCore hAbsent hCount hG
    obtain ⟨k, a, hRow, _, _, hLower, _⟩ := core45_far_small_binary_support_threshold
      h hS hm4 he4 hb hCore hAbsent hCount hG
    have hRows : ∀ row ∈ farSmallBinarySupportRows, 2659 < row.1 → 255 ≤ row.2.2 := by
      decide +kernel
    have hPow : (10 : ℕ) ^ 255 ≤ 10 ^ a :=
      Nat.pow_le_pow_right (by decide) (hRows _ hRow hsHigh)
    exact (hPow.trans_lt hLower).not_ge (hUpper.trans (by decide +kernel : (10 : ℕ) ^ 238 ≤ 10 ^ 255))
  have hPair := core45_far_five_large_half_index_pair_mem h hS hm4 he4 hb hCore hAbsent hCount hG
  rw [farFiveLargeHalfIndexPairs, Finset.mem_filter, Finset.mem_product] at hPair
  have heUpper := hPair.2.2
  have hsMem : padicValNat 2 n / 2 ∈ farSingleSophieFourBinaryIndices := by
    rw [farSingleSophieFourBinaryIndices, Finset.mem_filter]
    exact ⟨hPair.1.1, hs⟩
  exact ⟨hsMem, by omega, by omega⟩

#print axioms core45_far_small_binary_support_le_238_of_five_large
#print axioms core45_far_first_seven_valuation_bounds

end OMA.Erdos1052Z11FarFirstSevenValuationBounds
