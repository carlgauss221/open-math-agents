import Erdos1052Z11FarFourteenImpossible
import Erdos1052Z11Core45ElevenExponentCases

namespace OMA.Erdos1052Z11FarSixteenWithCertifiedElevenExponents

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11FarFourteenImpossible (far_sixteen_exterior_primes)

-- Reuses CataP97's exponent split at eb0bde43b0321b0ede8caf776a3489119f22c305.

/-- Under the hypotheses for either far core, at least sixteen simple exterior primes occur. -/
theorem far_core_requires_sixteen_exteriors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    16 ≤ (P \ coreWith2179742219647188991 b).card := by
  obtain ⟨_, _, hCases⟩ := fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore
  have he382 : 382 ≤ n.factorization 11 := by
    rcases hCases with hSmall | hSmall | hLarge <;> omega
  exact far_sixteen_exterior_primes h hS hm4 he4 hb hCore hAbsent he382

end OMA.Erdos1052Z11FarSixteenWithCertifiedElevenExponents
