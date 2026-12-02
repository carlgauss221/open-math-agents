import Erdos1052Z11TwoBinaryTwoNonseedCasesAtTwenty
import Erdos1052Z11TwoBinaryExclude7522OfSmallSupport
import Erdos1052Z11SmallBinarySupportAtThreeExponents

namespace OMA.Erdos1052Z11TwoBinaryTwoNonseedTwoCasesAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11TwoBinaryTwoNonseedCasesAtTwenty (core45_two_binary_two_nonseed_cases_at_twenty)
open OMA.Erdos1052Z11TwoBinaryExclude7522OfSmallSupport
  (core45_two_binary_ne_7522_of_at_most_five_small)
open OMA.Erdos1052Z11SophieSourceBudget (core45_small_binary_support_le_five_at_twenty)

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

/-- The two-binary, two-nonseed profile leaves binary exponent 5314 or 5318
in either core. -/
theorem core45_two_binary_two_nonseed_two_cases_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → N.card = 2 → m = 5314 ∨ m = 5318 := by
  intro P T G m e B N hCount hG hB hN
  have hm := (core45_two_binary_two_nonseed_cases_at_twenty
    h hS hm4 he4 hb hCore hCount hG hB hN).2
  have hSmall := core45_small_binary_support_le_five_at_twenty
    h hS hm4 he4 hb hCore hm hCount hG
  have hNe := core45_two_binary_ne_7522_of_at_most_five_small
    h hS hm4 he4 hb hCore hCount hG hB hN hSmall
  exact hm.elim Or.inl (fun h => Or.inr (h.resolve_right hNe))

#print axioms core45_two_binary_two_nonseed_two_cases_at_twenty

end OMA.Erdos1052Z11TwoBinaryTwoNonseedTwoCasesAtTwenty
