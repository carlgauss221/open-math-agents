import Erdos1052Z11Core45EighteenExteriorsOfChecks
import Erdos1052Z11NearFifthDenominatorProfiles

namespace OMA.Erdos1052Z11Core45EighteenExteriorPrimes

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45EighteenExteriorsOfChecks (core45_eighteen_exteriors_of_profiles)
open OMA.Erdos1052Z11NearFifthDenominatorTraversal (near_fifth_denominator_profiles_checked)

/-- Each 45-prime core forces at least eighteen simple exterior primes. -/
theorem core45_requires_eighteen_exteriors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    18 ≤ (P \ coreWith2179742219647188991 b).card :=
  core45_eighteen_exteriors_of_profiles h hS hm4 he4 hb hCore
    (fun _ hc => near_fifth_denominator_profiles_checked hb hc)

#print axioms core45_requires_eighteen_exteriors

end OMA.Erdos1052Z11Core45EighteenExteriorPrimes
