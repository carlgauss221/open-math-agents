import Erdos1052Z11ElevenExponentAtLeast4000AtTwenty
import Erdos1052Z11ElevenCasesBetween4000And4300

namespace OMA.Erdos1052Z11ElevenExponentAtLeast4282AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenExponentAtLeast4000AtTwenty (core45_single_large_nonseed_eleven_ge_4000_at_twenty)
open OMA.Erdos1052Z11ElevenCasesBetween4000And4300 (core45_eleven_exponent_cases_between_4000_4300)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- In the six-large profile the eleven exponent reaches the sole retained
case in the next interval. -/
theorem core45_single_large_nonseed_eleven_ge_4282_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 4282 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! heHi
  have heLo := core45_single_large_nonseed_eleven_ge_4000_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  have he := core45_eleven_exponent_cases_between_4000_4300
    h hS hm4 he4 hb hCore heLo (by omega : e < 4300)
  change e = 4282 at he
  omega

#print axioms core45_single_large_nonseed_eleven_ge_4282_at_twenty

end OMA.Erdos1052Z11ElevenExponentAtLeast4282AtTwenty
