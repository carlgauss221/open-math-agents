import Erdos1052Z11SixLargeResidueCasesAtTwenty
import Erdos1052Z11ThreeSupplierClosureAtTwenty
import Erdos1052Z11Core45SixLargeAtTwenty

namespace OMA.Erdos1052Z11ExcludeSixLargeAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeResidueCasesAtTwenty (core45_six_large_residue_cases_at_twenty)
open OMA.Erdos1052Z11ThreeSupplierClosureAtTwenty
  (core45_three_supplier_residue_cases_impossible_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeAtTwenty (core45_six_large_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

/-- Neither 45-prime core admits exactly six exterior primes above `10^45`
when it has at most twenty exterior primes. -/
theorem core45_six_large_impossible_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n ↔ z = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun z => ¬ z ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun z => 10 ^ 45 < z)
    T.card ≤ 20 → G.card ≠ 6 := by
  intro P T G hCount hG
  obtain ⟨_, _, hN, hm, he⟩ := core45_six_large_residue_cases_at_twenty
    h hS hm4 he4 hb hCore hCount hG
  exact core45_three_supplier_residue_cases_impossible_at_twenty
    h hS hm4 he4 hb hCore hCount hG hN hm he

/-- At most twenty exterior primes forces at least seven of them above `10^45`. -/
theorem core45_at_least_seven_large_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n ↔ z = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun z => ¬ z ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun z => 10 ^ 45 < z)
    T.card ≤ 20 → 7 ≤ G.card := by
  intro P T G hCount
  have hLower : 6 ≤ G.card := core45_six_large_at_twenty h hS hm4 he4 hb hCore hCount
  have hNotSix : G.card ≠ 6 := core45_six_large_impossible_at_twenty h hS hm4 he4 hb hCore hCount
  omega

#print axioms core45_six_large_impossible_at_twenty
#print axioms core45_at_least_seven_large_at_twenty

end OMA.Erdos1052Z11ExcludeSixLargeAtTwenty
