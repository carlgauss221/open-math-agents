import Erdos1052Z11SingleNonseedTwoLargeEleven
import Erdos1052Z11AtMostTwoLargeElevenSeedPrimes

namespace OMA.Erdos1052Z11SingleNonseedExactlyTwoLargeEleven

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleNonseedTwoLargeEleven
  (core45_one_large_nonseed_has_two_large_eleven)
open OMA.Erdos1052Z11AtMostTwoLargeElevenSeedPrimes
  (core45_single_nonseed_has_at_most_two_large_eleven_primes)

/-- The only possible number of large eleven seed divisors with one large
exterior outside both seeds is two. -/
theorem core45_single_nonseed_has_exactly_two_large_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 1 → (G.filter (fun y => y ∣ Y)).card = 2 := by
  dsimp only
  intro hCount hG hN
  have hUpper := core45_single_nonseed_has_at_most_two_large_eleven_primes
    h hS hm4 he4 hb hCore hCount hG hN
  have hLower := core45_one_large_nonseed_has_two_large_eleven
    h hS hm4 he4 hb hCore hCount hG hN
  omega

#print axioms core45_single_nonseed_has_exactly_two_large_eleven

end OMA.Erdos1052Z11SingleNonseedExactlyTwoLargeEleven
