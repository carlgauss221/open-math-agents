import Erdos1052Z11NearBothSeedPrefixesOfSevenLarge
import Erdos1052Z11NearSevenLargeAtEighteen

namespace OMA.Erdos1052Z11NearBothSeedPrefixesAtEighteen

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSevenLargeAtEighteen (core45_near_seven_large_at_eighteen)
open OMA.Erdos1052Z11NearBothSeedPrefixesOfSevenLarge
  (core45_near_both_seed_factors_outside_ten_of_seven_large)

/-- Among the eleven small exteriors, only the last can divide either seed. -/
theorem core45_near_both_seed_factors_outside_ten_at_eighteen {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 →
      ∃ U ⊆ S, U.card = 10 ∧ c ∈ U ∧
        (∀ p ∈ U, (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e)) ∧
        ∃ q ∈ T \ U, q ≤ 10 ^ 45 ∧ (∀ a ∈ T \ U, q ≤ a) ∧ S \ U = {q} ∧
          (∀ p ∈ S, p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e → p = q) := by
  intro P T S m e hCount
  have hG := core45_near_seven_large_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  exact core45_near_both_seed_factors_outside_ten_of_seven_large h hS hm4 he4 hb hCore hc hcD
    hCount hG

#print axioms core45_near_both_seed_factors_outside_ten_at_eighteen

end OMA.Erdos1052Z11NearBothSeedPrefixesAtEighteen
