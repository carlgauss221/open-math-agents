import Erdos1052Z11ElevenExponentAtLeast13080AtTwenty
import Erdos1052Z11RefinedElevenUpperFromTwoBinaryCasesAtTwenty

namespace OMA.Erdos1052Z11TwoLargeNonseedsAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_at_twenty)
open OMA.Erdos1052Z11ElevenExponentAtLeast13080AtTwenty
  (core45_single_large_nonseed_eleven_ge_13080_at_twenty)
open OMA.Erdos1052Z11RefinedElevenUpperFromTwoBinaryCasesAtTwenty
  (core45_single_large_nonseed_eleven_le_13078_from_two_binary_cases_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- Six large exteriors among at most twenty force two outside both seeds. -/
theorem core45_two_large_nonseeds_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → 2 ≤ N.card := by
  intro P T G m e N hCount hG
  have hNonempty : N.Nonempty := (core45_nonseed_at_twenty h hS hm4 he4 hb hCore hCount).1
  have hPos : 0 < N.card := Finset.card_pos.mpr hNonempty
  by_contra! hSmall
  have hOne : N.card = 1 := by omega
  have hLo := core45_single_large_nonseed_eleven_ge_13080_at_twenty h hS hm4 he4 hb hCore
    hCount hG hOne
  have hHi := core45_single_large_nonseed_eleven_le_13078_from_two_binary_cases_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  exact (by decide : ¬ 13080 ≤ 13078) (hLo.trans hHi)

#print axioms core45_two_large_nonseeds_at_twenty

end OMA.Erdos1052Z11TwoLargeNonseedsAtTwenty
