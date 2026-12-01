import Erdos1052Z11FarTwentyExteriors
import Erdos1052Z11NearTwentyExteriors

namespace OMA.Erdos1052Z11Core45TwentyExteriors

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarTwentyExteriors (core45_far_twenty_exteriors)
open OMA.Erdos1052Z11NearTwentyExteriors (core45_near_twenty_exteriors)

/-- The two 45-prime cores each require at least twenty additional simple primes. -/
theorem core45_twenty_exteriors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    20 ≤ T.card := by
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    exact core45_near_twenty_exteriors h hS hm4 he4 hb hCore hc hcD
  · exact core45_far_twenty_exteriors h hS hm4 he4 hb hCore (fun c hc hcD => hClose ⟨c, hc, hcD⟩)

#print axioms core45_twenty_exteriors

end OMA.Erdos1052Z11Core45TwentyExteriors
