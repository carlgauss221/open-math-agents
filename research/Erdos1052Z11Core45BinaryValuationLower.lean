import Erdos1052Z11BinarySmallFactorExclusions
import Erdos1052Z11NearExactTwelveCertifiedClosure

namespace OMA.Erdos1052Z11Core45BinaryValuationLower

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExactTwelveCertifiedClosure (fourteen_exterior_primes_for_either_core)
open OMA.Erdos1052Z11BinarySmallFactorExclusions (binary_valuation_not_mem mem_exclusions_of_range)

set_option maxRecDepth 14000

/-- Both original cores require fourteen exterior primes and binary exponent at least 566. -/
theorem fourteen_exterior_and_binary_ge_566 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    14 ≤ (P \ coreWith2179742219647188991 b).card ∧ 566 ≤ padicValNat 2 n := by
  obtain ⟨hCount,hmLo⟩ := fourteen_exterior_primes_for_either_core h hS hm4 he4 hb hCore
  refine ⟨hCount, le_of_not_gt fun hmHi => ?_⟩
  exact binary_valuation_not_mem h hS hm4 he4 hb hCore
    (mem_exclusions_of_range hmLo hmHi hm4)

end OMA.Erdos1052Z11Core45BinaryValuationLower
