import Erdos1052Z11NearFourteenTenSmallExteriors
import Erdos1052Z11FarFourteenBinaryHalfPrime

namespace OMA.Erdos1052Z11NearFourteenBinaryHalfPrime

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourteenTenSmallExteriors (near_fourteen_ten_small_exteriors)
open OMA.Erdos1052Z11FarFourteenBinaryHalfPrime (core45_binary_half_prime_of_ten_small_exteriors)

/-- The binary half-exponent must be prime with a close prime and
at most fourteen exterior primes beyond the original core. -/
theorem near_fourteen_binary_half_prime {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → (padicValNat 2 n / 2).Prime := by
  dsimp only
  intro hCount
  obtain ⟨U, hU, hCard, hSmall, hWeight, hProd⟩ :=
    near_fourteen_ten_small_exteriors h hS hm4 he4 hb hCore hc hcD he382 hCount
  apply core45_binary_half_prime_of_ten_small_exteriors h hS hm4 he4 hb hCore he382 hCount
  exact ⟨U, hU, hCard, hSmall, hWeight.trans (by decide), hProd.trans (by decide +kernel)⟩

end OMA.Erdos1052Z11NearFourteenBinaryHalfPrime
