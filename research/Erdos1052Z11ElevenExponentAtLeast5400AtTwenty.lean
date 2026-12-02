import Erdos1052Z11ElevenExponentAtLeast5000AtTwenty
import Erdos1052Z11ElevenCasesBetween5000And5400
import Erdos1052Z11ProductTerminalRows5078
import Erdos1052Z11ProductTerminalRows5114
import Erdos1052Z11ProductTerminalRows5218
import Erdos1052Z11ProductTerminalRows5234
import Erdos1052Z11ProductTerminalRows5242
import Erdos1052Z11ProductTerminalRows5266
import Erdos1052Z11ProductTerminalRows5314

namespace OMA.Erdos1052Z11ElevenExponentAtLeast5400AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenExponentAtLeast5000AtTwenty (core45_single_large_nonseed_eleven_ge_5000_at_twenty)
open OMA.Erdos1052Z11ElevenCasesBetween5000And5400 (core45_eleven_exponent_cases_between_5000_5400)
open OMA.Erdos1052Z11ProductTerminalCofactorAtTwenty (ProductTerminalRowsCover)
open OMA.Erdos1052Z11ProductTerminalRowsExcludeAtTwenty (core45_terminal_rows_exclude_at_twenty)
open OMA.Erdos1052Z11ProductTerminalRows5078 (product_terminal_row_covered5078)
open OMA.Erdos1052Z11ProductTerminalRows5114 (product_terminal_row_covered5114)
open OMA.Erdos1052Z11ProductTerminalRows5218 (product_terminal_row_covered5218)
open OMA.Erdos1052Z11ProductTerminalRows5234 (product_terminal_row_covered5234)
open OMA.Erdos1052Z11ProductTerminalRows5242 (product_terminal_row_covered5242)
open OMA.Erdos1052Z11ProductTerminalRows5266 (product_terminal_row_covered5266)
open OMA.Erdos1052Z11ProductTerminalRows5314 (product_terminal_row_covered5314)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The seven checked product covers exclude the rest of the interval below 5400. -/
theorem core45_single_large_nonseed_eleven_ge_5400_at_twenty {n b : ℕ}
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
      5400 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! heHi
  have heLo := core45_single_large_nonseed_eleven_ge_5000_at_twenty h hS hm4 he4 hb hCore
    hCount hG hOne
  have he := core45_eleven_exponent_cases_between_5000_5400
    h hS hm4 he4 hb hCore heLo heHi
  have hRows : ProductTerminalRowsCover (n.factorization 11) := by
    change ProductTerminalRowsCover e
    change e ∈ ([5078, 5114, 5218, 5234, 5242, 5266, 5314] : List ℕ) at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he | he | he | he | he <;> rw [he]
    · exact @product_terminal_row_covered5078
    · exact @product_terminal_row_covered5114
    · exact @product_terminal_row_covered5218
    · exact @product_terminal_row_covered5234
    · exact @product_terminal_row_covered5242
    · exact @product_terminal_row_covered5266
    · exact @product_terminal_row_covered5314
  exact core45_terminal_rows_exclude_at_twenty h hS hm4 he4 hb hCore hRows hCount hG hOne

#print axioms core45_single_large_nonseed_eleven_ge_5400_at_twenty

end OMA.Erdos1052Z11ElevenExponentAtLeast5400AtTwenty
