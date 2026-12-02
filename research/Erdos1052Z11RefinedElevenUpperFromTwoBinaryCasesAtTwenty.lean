import Erdos1052Z11RefinedElevenUpperAtTwenty
import Erdos1052Z11TwoBinaryCasesUniformAtTwenty

/-! The refined upper bound using the established two binary exponents. -/

namespace OMA.Erdos1052Z11RefinedElevenUpperFromTwoBinaryCasesAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11TwoBinaryCasesUniformAtTwenty
  (core45_single_large_nonseed_two_binary_cases_at_twenty)
open OMA.Erdos1052Z11RefinedElevenUpperAtTwenty
  (core45_single_large_nonseed_eleven_le_13078_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

/-- Both cores have eleven exponent at most 13078 in the profile with one
large nonseed. -/
theorem core45_single_large_nonseed_eleven_le_13078_from_two_binary_cases_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e ≤ 13078 := by
  intro P T G m e N hCount hG hOne
  have hm := (core45_single_large_nonseed_two_binary_cases_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne).1
  change m = 5314 ∨ m = 5318 at hm
  have hmBound : m ≤ 5318 := hm.elim
    (fun hEq => hEq.symm ▸ (by decide : 5314 ≤ 5318))
    (fun hEq => hEq.symm ▸ Nat.le_refl 5318)
  exact core45_single_large_nonseed_eleven_le_13078_at_twenty
    h hS hm4 he4 hb hCore hmBound hCount hG hOne

#print axioms core45_single_large_nonseed_eleven_le_13078_from_two_binary_cases_at_twenty

end OMA.Erdos1052Z11RefinedElevenUpperFromTwoBinaryCasesAtTwenty
