import Erdos1052Z11LargeNonseedAtFourteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNinePrefixBudgetAtEighteen

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open private binary_prefix_budget from Erdos1052Z11LargeNonseedAtFourteen

/-- The far profile supplies nine small exterior primes with binary successor
valuation at most 873 in total. -/
theorem core45_far_nine_prefix_budget_for_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∃ U ⊆ T, U.card = 9 ∧ (∀ p ∈ U, p < 5 * 10 ^ 45) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 873 := by
  obtain ⟨U, hU, hCard, hSmall, hWeight⟩ := binary_prefix_budget (k := 97)
    (far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent)
    (by decide +kernel) (by decide +kernel)
  exact ⟨U, hU, hCard, fun p hp => (hSmall p hp).trans_le (by decide +kernel), hWeight⟩

#print axioms core45_far_nine_prefix_budget_for_eighteen

end OMA.Erdos1052Z11FarNinePrefixBudgetAtEighteen
