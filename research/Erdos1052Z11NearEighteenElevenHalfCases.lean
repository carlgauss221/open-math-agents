import Erdos1052Z11NearEighteenDenominatorModel
import Erdos1052Z11ShortDivisorOfCompositeEleven

namespace OMA.Erdos1052Z11NearEighteenElevenHalfCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenDenominatorModel (core45_near_eighteen_exponents_bounded)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_eleven_half_prime_or_short_product)

/-- With seven large exteriors, the near profile has a prime eleven half-index
or one of three products of the surviving small indices. -/
theorem core45_near_eighteen_eleven_half_cases {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    T.card ≤ 18 → G.card = 7 → t.Prime ∨ t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2 := by
  intro P T G t hCount hG
  have he := (core45_near_eighteen_exponents_bounded h hS hm4 he4 hb hCore hc hcD hCount hG).2
  exact core45_eleven_half_prime_or_short_product h hS hm4 he4 hb hCore (by omega)

#print axioms core45_near_eighteen_eleven_half_cases

end OMA.Erdos1052Z11NearEighteenElevenHalfCases
