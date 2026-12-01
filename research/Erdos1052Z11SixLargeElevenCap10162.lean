import Erdos1052Z11BothBinarySeedSuppliers
import Erdos1052Z11FullBinaryPrefixExclusion
import Erdos1052Z11ThreeLargeNonseedElevenCap
import Erdos1052Z11ElevenHalfIndicesThrough20358

namespace OMA.Erdos1052Z11SixLargeElevenCap10162

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve (core45_binary_half_index_mem_at_six_large)
open OMA.Erdos1052Z11BothBinarySeedSuppliers (core45_both_binary_seed_primes_supply_of_prefix)
open OMA.Erdos1052Z11FullBinaryPrefixExclusion
  (far_prefix_prime_not_dvd_binary_at_most_six_large near_prefix_prime_not_dvd_binary_at_most_six_large)
open OMA.Erdos1052Z11ThreeLargeNonseedElevenCap
  (core45_eleven_le_10179_at_most_six_large_of_all_binary_suppliers)
open OMA.Erdos1052Z11ElevenHalfIndicesThrough20358
  (elevenHalvesThrough20358 core45_eleven_half_mem_through_20358)

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

/-- Each of the two large binary seed divisors supplies a prime outside the
two seeds whenever there are at most six large exterior primes. -/
theorem core45_both_binary_seed_primes_supply {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → B.card = 2 → ∀ p ∈ B, ∃ q ∈ N, q ∣ p + 1 := by
  intro P T G m e B N hCount hG
  have hs := core45_binary_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hmEq : padicValNat 2 n = 2 * (padicValNat 2 n / 2) := by omega
  exact core45_both_binary_seed_primes_supply_of_prefix h hS hm4 he4 hb hCore
    (fun p hp hPrime => by
      rw [hmEq]
      exact far_prefix_prime_not_dvd_binary_at_most_six_large hp hs hPrime)
    (fun p hp hPrime => by
      rw [hmEq]
      exact near_prefix_prime_not_dvd_binary_at_most_six_large hp hs hPrime) hCount hG

/-- The supply condition and the certified half-index catalogue give the
sharper eleven bound in both cores. -/
theorem core45_eleven_le_10162_at_most_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → n.factorization 11 ≤ 10162 := by
  intro P T G hCount hG
  have hBound := core45_eleven_le_10179_at_most_six_large_of_all_binary_suppliers
    h hS hm4 he4 hb hCore hCount hG (core45_both_binary_seed_primes_supply h hS hm4 he4 hb hCore hCount hG)
  have ht := core45_eleven_half_mem_through_20358 h hS hm4 he4 hb hCore hCount hG
  have hFinite : ∀ t ∈ elevenHalvesThrough20358, 2 * t ≤ 10179 → t ≤ 5081 := by decide +kernel
  have hLast := hFinite (n.factorization 11 / 2) ht (by omega)
  omega

#print axioms core45_both_binary_seed_primes_supply
#print axioms core45_eleven_le_10162_at_most_six_large

end OMA.Erdos1052Z11SixLargeElevenCap10162
