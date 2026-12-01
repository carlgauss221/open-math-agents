import Erdos1052Z11NearSixLargeShortSeedPrefixBudget
import Erdos1052Z11Core45SixLargeShortElevenBinaryCases

namespace OMA.Erdos1052Z11NearSixLargeShortElevenBinaryRefinement

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeShortElevenBinaryCases
  (shortElevenBinaryPairsNear core45_six_large_short_eleven_binary_cases_with_near_budget)
open OMA.Erdos1052Z11NearSixLargeShortSeedPrefixBudget
  (core45_near_six_large_short_eleven_joint_prefix_weight_budget)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- The seven-prime close prefix and its seed exclusions leave twenty
pairs in the short eleven window. -/
theorem core45_near_six_large_short_eleven_binary_cases {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let s := padicValNat 2 n / 2
    T.card ≤ 20 → G.card = 6 → e < 1138 →
      (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1081 + (if s = 3041 then 149 else 0) ∧
      (e, s) ∈ shortElevenBinaryPairsNear := by
  intro P T S G e s hCount hG heHi
  have hBudget := core45_near_six_large_short_eleven_joint_prefix_weight_budget
    h hS hm4 he4 hb hCore hc hcD hCount hG heHi
  exact (core45_six_large_short_eleven_binary_cases_with_near_budget
    h hS hm4 he4 hb hCore hCount hG heHi).2.2 hBudget

#print axioms core45_near_six_large_short_eleven_binary_cases

end OMA.Erdos1052Z11NearSixLargeShortElevenBinaryRefinement
