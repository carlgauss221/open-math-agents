import Erdos1052Z11SaturatedElevenHalfPrime
import Erdos1052Z11Core45ElevenExponentCases

namespace OMA.Erdos1052Z11SaturatedElevenHalfPrimeWithCertifiedIndices

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases
  (fourteen_exterior_and_eleven_cases core45_thirteen_not_dvd)
open OMA.Erdos1052Z11SaturatedElevenHalfPrime
  (core45_saturated_requires_prime_eleven_half_of_prime_index_bound)

-- The lower bound on prime factors of the eleven half-exponent uses CataP97's
-- certified module at eb0bde43b0321b0ede8caf776a3489119f22c305, as in #635299.

/-- The extremal binary factor counts force the eleven half-exponent to be prime. -/
theorem core45_saturated_binary_requires_prime_eleven_half {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let k := (padicValNat 2 n / 2).primeFactorsList.length
    T.card ≤ 14 → (k = 6 ∨ ((∀ c ∈ closePrimes, ¬ c ∣ n) ∧ k = 3)) →
    (n.factorization 11 / 2).Prime := by
  obtain ⟨_, _, heCases⟩ := fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore
  have he382 : 382 ≤ n.factorization 11 := by rcases heCases with h382 | h386 | h838 <;> omega
  have hLow (p : ℕ) (hp : p.Prime) (hd : p ∣ n.factorization 11 / 2) : 191 ≤ p :=
    Erdos1052ElevenExponentExclusions.eleven_half_prime_dvd_ge_191
      ⟨prod_eq_two_mul h, h.2⟩ hS he4 hm4 (core45_thirteen_not_dvd h hS hm4 he4 hb hCore) hp hd
  exact core45_saturated_requires_prime_eleven_half_of_prime_index_bound
    h hS hm4 he4 hb hCore he382 hLow

end OMA.Erdos1052Z11SaturatedElevenHalfPrimeWithCertifiedIndices
