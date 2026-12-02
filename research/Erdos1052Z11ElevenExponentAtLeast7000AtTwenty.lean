import Erdos1052Z11ElevenExponentAtLeast5800AtTwenty
import Erdos1052Z11ElevenCasesBetween5800And7000
import Erdos1052Z11ProductTerminalRows5834
import Erdos1052Z11ProductTerminalRows5878
import Erdos1052Z11ProductTerminalRows6098
import Erdos1052Z11ProductTerminalRows6122
import Erdos1052Z11ProductTerminalRows6338
import Erdos1052Z11ProductTerminalRows6382
import Erdos1052Z11ProductTerminalRows6506
import Erdos1052Z11ProductTerminalRows6658
import Erdos1052Z11ProductTerminalRows6662
import Erdos1052Z11ProductTerminalRows6686
import Erdos1052Z11ProductTerminalRows6746
import Erdos1052Z11ProductTerminalRows6866
import Erdos1052Z11ProductTerminalRows6922
import Erdos1052Z11ProductTerminalRows6926

namespace OMA.Erdos1052Z11ElevenExponentAtLeast7000AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenExponentAtLeast5800AtTwenty (core45_single_large_nonseed_eleven_ge_5800_at_twenty)
open OMA.Erdos1052Z11ElevenCasesBetween5800And7000 (core45_eleven_exponent_cases_between_5800_7000)
open OMA.Erdos1052Z11ProductTerminalCofactorAtTwenty (ProductTerminalRowsCover)
open OMA.Erdos1052Z11ProductTerminalRowsExcludeAtTwenty (core45_terminal_rows_exclude_at_twenty)
open OMA.Erdos1052Z11ProductTerminalRows5834 (product_terminal_row_covered5834)
open OMA.Erdos1052Z11ProductTerminalRows5878 (product_terminal_row_covered5878)
open OMA.Erdos1052Z11ProductTerminalRows6098 (product_terminal_row_covered6098)
open OMA.Erdos1052Z11ProductTerminalRows6122 (product_terminal_row_covered6122)
open OMA.Erdos1052Z11ProductTerminalRows6338 (product_terminal_row_covered6338)
open OMA.Erdos1052Z11ProductTerminalRows6382 (product_terminal_row_covered6382)
open OMA.Erdos1052Z11ProductTerminalRows6506 (product_terminal_row_covered6506)
open OMA.Erdos1052Z11ProductTerminalRows6658 (product_terminal_row_covered6658)
open OMA.Erdos1052Z11ProductTerminalRows6662 (product_terminal_row_covered6662)
open OMA.Erdos1052Z11ProductTerminalRows6686 (product_terminal_row_covered6686)
open OMA.Erdos1052Z11ProductTerminalRows6746 (product_terminal_row_covered6746)
open OMA.Erdos1052Z11ProductTerminalRows6866 (product_terminal_row_covered6866)
open OMA.Erdos1052Z11ProductTerminalRows6922 (product_terminal_row_covered6922)
open OMA.Erdos1052Z11ProductTerminalRows6926 (product_terminal_row_covered6926)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The 14 checked product covers exclude the rest of the interval from 5800 through 6999. -/
theorem core45_single_large_nonseed_eleven_ge_7000_at_twenty {n b : ℕ}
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
      7000 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! heHi
  have heLo := core45_single_large_nonseed_eleven_ge_5800_at_twenty h hS hm4 he4 hb hCore
    hCount hG hOne
  have he := core45_eleven_exponent_cases_between_5800_7000
    h hS hm4 he4 hb hCore heLo heHi
  have hRows : ProductTerminalRowsCover (n.factorization 11) := by
    change ProductTerminalRowsCover e
    change e ∈ ([5834, 5878, 6098, 6122, 6338, 6382, 6506, 6658, 6662,
      6686, 6746, 6866, 6922, 6926] : List ℕ) at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he <;> rw [he]
    · exact @product_terminal_row_covered5834
    · exact @product_terminal_row_covered5878
    · exact @product_terminal_row_covered6098
    · exact @product_terminal_row_covered6122
    · exact @product_terminal_row_covered6338
    · exact @product_terminal_row_covered6382
    · exact @product_terminal_row_covered6506
    · exact @product_terminal_row_covered6658
    · exact @product_terminal_row_covered6662
    · exact @product_terminal_row_covered6686
    · exact @product_terminal_row_covered6746
    · exact @product_terminal_row_covered6866
    · exact @product_terminal_row_covered6922
    · exact @product_terminal_row_covered6926
  exact core45_terminal_rows_exclude_at_twenty h hS hm4 he4 hb hCore hRows hCount hG hOne

#print axioms core45_single_large_nonseed_eleven_ge_7000_at_twenty

end OMA.Erdos1052Z11ElevenExponentAtLeast7000AtTwenty
