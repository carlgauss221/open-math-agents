import Erdos1052Z11NearSixteenTwelveShort
import Erdos1052Z11NearSixteenBinary14400

namespace OMA.Erdos1052Z11NearSixteenRefinedBinaryBound

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenTwelveShort (core45_near_twelve_short_at_sixteen)
open OMA.Erdos1052Z11NearSixteenBinary14400 (core45_near_sixteen_binary_lt_14390_of_prefix)

/-- Twelve bounded exterior primes sharpen the upper bound for the binary
valuation in all the close profiles with at most sixteen exteriors. -/
theorem core45_near_sixteen_binary_lt_14390 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → padicValNat 2 n < 14390 := by
  dsimp only
  intro hCount
  obtain ⟨U, hU, hUCard, _, hUWeight, _, hUProd⟩ :=
    core45_near_twelve_short_at_sixteen h hS hm4 he4 hb hCore hc hcD hCount
  exact core45_near_sixteen_binary_lt_14390_of_prefix
    h hS hm4 he4 hb hCore hc hcD hCount hU hUCard hUWeight hUProd

#print axioms core45_near_sixteen_binary_lt_14390

end OMA.Erdos1052Z11NearSixteenRefinedBinaryBound
