import Erdos1052PrimeIndexCertificates
import Erdos1052Z11BinaryIndexSuccessor
import Erdos1052Z11NestedSophieDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryHalf3041Obstruction

open OMA.Erdos1052Z11BinaryIndexSuccessor (core45_binary_not_dvd_of_small_successor)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus)
open private prime_of_proth_certificate squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 6800

private def factor3041 : ℕ := sophieMinus 3041

private theorem factor3041_prime : factor3041.Prime := by
  apply prime_of_proth_certificate (a := 13) (n := 1520) (k := 2 ^ 1520 - 1)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  have hBits : (2 ^ 1520 - 1) * 2 ^ 1520 < (2 : ℕ) ^ 3041 := by decide +kernel
  have hCheck : squarePower factor3041 13 3041 ((2 ^ 1520 - 1) * 2 ^ 1520) = factor3041 - 1 := by
    decide +kernel
  have hMod := squarePower_modEq factor3041 13 3041 ((2 ^ 1520 - 1) * 2 ^ 1520) hBits
  rw [hCheck] at hMod
  exact hMod.symm

private theorem factor3041_dvd_quotient : factor3041 ∣ (2 ^ (2 * 3041) + 1) / 5 := by
  decide +kernel

/-- The negative Sophie Germain factor at half-index 3041 forces a successor
prime below the exterior floor for both cores. -/
theorem core45_binary_half_ne_3041 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    padicValNat 2 n / 2 ≠ 3041 := by
  intro hs
  have hm : padicValNat 2 n = 2 * 3041 := by omega
  have hRaw : factor3041 ∣ (2 : ℕ) ^ (2 * 3041) + 1 :=
    factor3041_dvd_quotient.trans (Nat.div_dvd_of_dvd (by decide +kernel : 5 ∣ 2 ^ (2 * 3041) + 1))
  have hOut : ∀ b ∈ partners, 193 ∉ coreWith2179742219647188991 b := by decide +kernel
  have hIndex := core45_binary_not_dvd_of_small_successor h hS hm4 he4 hb hCore
    (j := 3041) (q := factor3041) (p := 193) (by decide) factor3041_prime
    (by decide +kernel) (by decide +kernel) hRaw (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide) (hOut b hb)
  apply hIndex
  rw [hm]
  decide

end OMA.Erdos1052Z11BinaryHalf3041Obstruction
