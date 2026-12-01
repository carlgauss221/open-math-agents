import Erdos1052PrimeIndexCertificates
import Erdos1052Z11BinaryIndexSuccessor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryHalves3389And3533Obstructions

open OMA.Erdos1052Z11BinaryIndexSuccessor (core45_binary_not_dvd_of_small_successor)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 7500

-- FactorDB supplied the two initial divisor candidates. The Lucas certificates
-- and successor divisibilities are checked below.
-- https://factordb.com/index.php?query=2%5E6778%2B1
-- https://factordb.com/index.php?query=2%5E7066%2B1

private theorem prime_387749 : Nat.Prime 387749 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 2, 31, 53, 59] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5428487 : Nat.Prime 5428487 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 7, 387749] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_387749

private theorem prime_36183419 : Nat.Prime 36183419 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 53, 179, 1907] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_541861937294157972258937 : Nat.Prime 541861937294157972258937 := by
  apply prime_of_lucas_list (a := 5) (fuel := 79) (by decide +kernel)
    [2, 2, 2, 3, 13, 2609, 3389, 5428487, 36183419] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5428487
  · exact prime_36183419

private theorem prime_168463 : Nat.Prime 168463 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 3, 7, 7, 191] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4636467431371 : Nat.Prime 4636467431371 := by
  apply prime_of_lucas_list (a := 3) (fuel := 43) (by decide +kernel)
    [2, 3, 3, 5, 83, 13327, 46573] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_204271571684530077225394217 : Nat.Prime 204271571684530077225394217 := by
  apply prime_of_lucas_list (a := 7) (fuel := 88) (by decide +kernel)
    [2, 2, 2, 19, 487, 3533, 168463, 4636467431371] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_168463
  · exact prime_4636467431371

private theorem successor_exclusions : ∀ b ∈ partners,
    37 ∉ coreWith2179742219647188991 b ∧ 389 ∉ coreWith2179742219647188991 b := by
  decide +kernel

/-- The seed factor at half-index 3389 forces the unavailable successor prime 37. -/
theorem core45_binary_half_ne_3389 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    padicValNat 2 n / 2 ≠ 3389 := by
  intro hs
  have hm : padicValNat 2 n = 2 * 3389 := by omega
  have hSeed : (541861937294157972258937 : ℕ) ∣ (2 ^ (2 * 3389) + 1) / 5 := by
    decide +kernel
  have hRaw := hSeed.trans (Nat.div_dvd_of_dvd (by decide +kernel : 5 ∣ 2 ^ (2 * 3389) + 1))
  have hIndex := core45_binary_not_dvd_of_small_successor h hS hm4 he4 hb hCore
    (j := 3389) (q := 541861937294157972258937) (p := 37)
    (by decide) prime_541861937294157972258937 (by decide) (by decide) hRaw
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide) (successor_exclusions b hb).1
  apply hIndex
  rw [hm]
  decide

/-- The seed factor at half-index 3533 forces the unavailable successor prime 389. -/
theorem core45_binary_half_ne_3533 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    padicValNat 2 n / 2 ≠ 3533 := by
  intro hs
  have hm : padicValNat 2 n = 2 * 3533 := by omega
  have hSeed : (204271571684530077225394217 : ℕ) ∣ (2 ^ (2 * 3533) + 1) / 5 := by
    decide +kernel
  have hRaw := hSeed.trans (Nat.div_dvd_of_dvd (by decide +kernel : 5 ∣ 2 ^ (2 * 3533) + 1))
  have hIndex := core45_binary_not_dvd_of_small_successor h hS hm4 he4 hb hCore
    (j := 3533) (q := 204271571684530077225394217) (p := 389)
    (by decide) prime_204271571684530077225394217 (by decide) (by decide) hRaw
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide) (successor_exclusions b hb).2
  apply hIndex
  rw [hm]
  decide

end OMA.Erdos1052Z11BinaryHalves3389And3533Obstructions
