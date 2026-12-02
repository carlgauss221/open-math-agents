import Erdos1052Z11ExcludeEleven3202And3214AtTwenty
import Erdos1052Z11RemainingWindowFromRows
import Erdos1052Z11DividedLatticeRows3242
import Erdos1052Z11DividedLatticeRows3338
import Erdos1052Z11DividedLatticeRows3398
import Erdos1052Z11DividedLatticeRows3466
import Erdos1052Z11DividedLatticeRows3494

namespace OMA.Erdos1052Z11ElevenExponentAtLeast3566AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeEleven3202And3214AtTwenty (core45_five_eleven_exponents_below_3566_at_twenty)
open OMA.Erdos1052Z11RemainingWindowFromRows (core45_remaining_eleven_window_contradiction)
open OMA.Erdos1052Z11RefinedTerminalCofactorAtTwenty (RefinedTerminalRowsCover)
open OMA.Erdos1052Z11DividedLatticeRows3242 (divided_terminal_row_covered3242)
open OMA.Erdos1052Z11DividedLatticeRows3338 (divided_terminal_row_covered3338)
open OMA.Erdos1052Z11DividedLatticeRows3398 (divided_terminal_row_covered3398)
open OMA.Erdos1052Z11DividedLatticeRows3466 (divided_terminal_row_covered3466)
open OMA.Erdos1052Z11DividedLatticeRows3494 (divided_terminal_row_covered3494)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The remaining finite certificates force the eleven exponent to be at least 3566. -/
theorem core45_single_large_nonseed_eleven_ge_3566_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 3566 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! heHi
  have hCases := core45_five_eleven_exponents_below_3566_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne heHi
  have hCoverage : RefinedTerminalRowsCover e := by
    change e ∈ ([3242, 3338, 3398, 3466, 3494] : List ℕ) at hCases
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases
    rcases hCases with he | he | he | he | he <;> rw [he]
    · exact @divided_terminal_row_covered3242
    · exact @divided_terminal_row_covered3338
    · exact @divided_terminal_row_covered3398
    · exact @divided_terminal_row_covered3466
    · exact @divided_terminal_row_covered3494
  exact core45_remaining_eleven_window_contradiction h hS hm4 he4 hb hCore
    hCases hCoverage hCount hG hOne

#print axioms core45_single_large_nonseed_eleven_ge_3566_at_twenty

end OMA.Erdos1052Z11ElevenExponentAtLeast3566AtTwenty
