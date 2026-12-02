import Erdos1052Z11ElevenExponentAtLeast5400AtTwenty
import Erdos1052Z11ElevenCasesBetween5400And5800
import Erdos1052Z11ProductTerminalRows5594
import Erdos1052Z11ProductTerminalRows5606
import Erdos1052Z11ProductTerminalRows5674
import Erdos1052Z11ProductTerminalRows5686
import Erdos1052Z11ProductTerminalRows5702
import Erdos1052Z11ProductTerminalRows5714
import Erdos1052Z11ProductTerminalRows5758

namespace OMA.Erdos1052Z11ElevenExponentAtLeast5800AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenExponentAtLeast5400AtTwenty (core45_single_large_nonseed_eleven_ge_5400_at_twenty)
open OMA.Erdos1052Z11ElevenCasesBetween5400And5800 (core45_eleven_exponent_cases_between_5400_5800)
open OMA.Erdos1052Z11ProductTerminalCofactorAtTwenty (ProductTerminalRowsCover)
open OMA.Erdos1052Z11ProductTerminalRowsExcludeAtTwenty (core45_terminal_rows_exclude_at_twenty)
open OMA.Erdos1052Z11ProductTerminalRows5594 (product_terminal_row_covered5594)
open OMA.Erdos1052Z11ProductTerminalRows5606 (product_terminal_row_covered5606)
open OMA.Erdos1052Z11ProductTerminalRows5674 (product_terminal_row_covered5674)
open OMA.Erdos1052Z11ProductTerminalRows5686 (product_terminal_row_covered5686)
open OMA.Erdos1052Z11ProductTerminalRows5702 (product_terminal_row_covered5702)
open OMA.Erdos1052Z11ProductTerminalRows5714 (product_terminal_row_covered5714)
open OMA.Erdos1052Z11ProductTerminalRows5758 (product_terminal_row_covered5758)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The seven checked product covers exclude the rest of the interval below 5800. -/
theorem core45_single_large_nonseed_eleven_ge_5800_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      5800 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! heHi
  have heLo := core45_single_large_nonseed_eleven_ge_5400_at_twenty h hS hm4 he4 hb hCore
    hCount hG hOne
  have he := core45_eleven_exponent_cases_between_5400_5800
    h hS hm4 he4 hb hCore heLo heHi
  have hRows : ProductTerminalRowsCover (n.factorization 11) := by
    change ProductTerminalRowsCover e
    change e ∈ ([5594, 5606, 5674, 5686, 5702, 5714, 5758] : List ℕ) at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he | he | he | he | he <;> rw [he]
    · exact @product_terminal_row_covered5594
    · exact @product_terminal_row_covered5606
    · exact @product_terminal_row_covered5674
    · exact @product_terminal_row_covered5686
    · exact @product_terminal_row_covered5702
    · exact @product_terminal_row_covered5714
    · exact @product_terminal_row_covered5758
  exact core45_terminal_rows_exclude_at_twenty h hS hm4 he4 hb hCore hRows hCount hG hOne

#print axioms core45_single_large_nonseed_eleven_ge_5800_at_twenty

end OMA.Erdos1052Z11ElevenExponentAtLeast5800AtTwenty
