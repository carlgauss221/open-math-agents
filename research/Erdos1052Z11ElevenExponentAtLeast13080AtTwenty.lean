import Erdos1052Z11ElevenExponentAtLeast11000AtTwenty
import Erdos1052Z11ElevenCasesBetween11000And13080
import Erdos1052Z11ProductTerminalRows11038
import Erdos1052Z11ProductTerminalRows11042
import Erdos1052Z11ProductTerminalRows11278
import Erdos1052Z11ProductTerminalRows11282
import Erdos1052Z11ProductTerminalRows11302
import Erdos1052Z11ProductTerminalRows11314
import Erdos1052Z11ProductTerminalRows11402
import Erdos1052Z11ProductTerminalRows11422
import Erdos1052Z11ProductTerminalRows11474
import Erdos1052Z11ProductTerminalRows11602
import Erdos1052Z11ProductTerminalRows11614
import Erdos1052Z11ProductTerminalRows11642
import Erdos1052Z11ProductTerminalRows11678
import Erdos1052Z11ProductTerminalRows11702
import Erdos1052Z11ProductTerminalRows11714
import Erdos1052Z11ProductTerminalRows11734
import Erdos1052Z11ProductTerminalRows11806
import Erdos1052Z11ProductTerminalRows12058
import Erdos1052Z11ProductTerminalRows12086
import Erdos1052Z11ProductTerminalRows12134
import Erdos1052Z11ProductTerminalRows12146
import Erdos1052Z11ProductTerminalRows12182
import Erdos1052Z11ProductTerminalRows12266
import Erdos1052Z11ProductTerminalRows12326
import Erdos1052Z11ProductTerminalRows12346
import Erdos1052Z11ProductTerminalRows12398
import Erdos1052Z11ProductTerminalRows12406
import Erdos1052Z11ProductTerminalRows12526
import Erdos1052Z11ProductTerminalRows12542
import Erdos1052Z11ProductTerminalRows12574
import Erdos1052Z11ProductTerminalRows12602
import Erdos1052Z11ProductTerminalRows12622
import Erdos1052Z11ProductTerminalRows12674
import Erdos1052Z11ProductTerminalRows12778
import Erdos1052Z11ProductTerminalRows12962
import Erdos1052Z11ProductTerminalRows12982
import Erdos1052Z11ProductTerminalRows13058

namespace OMA.Erdos1052Z11ElevenExponentAtLeast13080AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenExponentAtLeast11000AtTwenty (core45_single_large_nonseed_eleven_ge_11000_at_twenty)
open OMA.Erdos1052Z11ElevenCasesBetween11000And13080 (core45_eleven_exponent_cases_between_11000_13080)
open OMA.Erdos1052Z11ProductTerminalCofactorAtTwenty (ProductTerminalRowsCover)
open OMA.Erdos1052Z11ProductTerminalRowsExcludeAtTwenty (core45_terminal_rows_exclude_at_twenty)
open OMA.Erdos1052Z11ProductTerminalRows11038 (product_terminal_row_covered11038)
open OMA.Erdos1052Z11ProductTerminalRows11042 (product_terminal_row_covered11042)
open OMA.Erdos1052Z11ProductTerminalRows11278 (product_terminal_row_covered11278)
open OMA.Erdos1052Z11ProductTerminalRows11282 (product_terminal_row_covered11282)
open OMA.Erdos1052Z11ProductTerminalRows11302 (product_terminal_row_covered11302)
open OMA.Erdos1052Z11ProductTerminalRows11314 (product_terminal_row_covered11314)
open OMA.Erdos1052Z11ProductTerminalRows11402 (product_terminal_row_covered11402)
open OMA.Erdos1052Z11ProductTerminalRows11422 (product_terminal_row_covered11422)
open OMA.Erdos1052Z11ProductTerminalRows11474 (product_terminal_row_covered11474)
open OMA.Erdos1052Z11ProductTerminalRows11602 (product_terminal_row_covered11602)
open OMA.Erdos1052Z11ProductTerminalRows11614 (product_terminal_row_covered11614)
open OMA.Erdos1052Z11ProductTerminalRows11642 (product_terminal_row_covered11642)
open OMA.Erdos1052Z11ProductTerminalRows11678 (product_terminal_row_covered11678)
open OMA.Erdos1052Z11ProductTerminalRows11702 (product_terminal_row_covered11702)
open OMA.Erdos1052Z11ProductTerminalRows11714 (product_terminal_row_covered11714)
open OMA.Erdos1052Z11ProductTerminalRows11734 (product_terminal_row_covered11734)
open OMA.Erdos1052Z11ProductTerminalRows11806 (product_terminal_row_covered11806)
open OMA.Erdos1052Z11ProductTerminalRows12058 (product_terminal_row_covered12058)
open OMA.Erdos1052Z11ProductTerminalRows12086 (product_terminal_row_covered12086)
open OMA.Erdos1052Z11ProductTerminalRows12134 (product_terminal_row_covered12134)
open OMA.Erdos1052Z11ProductTerminalRows12146 (product_terminal_row_covered12146)
open OMA.Erdos1052Z11ProductTerminalRows12182 (product_terminal_row_covered12182)
open OMA.Erdos1052Z11ProductTerminalRows12266 (product_terminal_row_covered12266)
open OMA.Erdos1052Z11ProductTerminalRows12326 (product_terminal_row_covered12326)
open OMA.Erdos1052Z11ProductTerminalRows12346 (product_terminal_row_covered12346)
open OMA.Erdos1052Z11ProductTerminalRows12398 (product_terminal_row_covered12398)
open OMA.Erdos1052Z11ProductTerminalRows12406 (product_terminal_row_covered12406)
open OMA.Erdos1052Z11ProductTerminalRows12526 (product_terminal_row_covered12526)
open OMA.Erdos1052Z11ProductTerminalRows12542 (product_terminal_row_covered12542)
open OMA.Erdos1052Z11ProductTerminalRows12574 (product_terminal_row_covered12574)
open OMA.Erdos1052Z11ProductTerminalRows12602 (product_terminal_row_covered12602)
open OMA.Erdos1052Z11ProductTerminalRows12622 (product_terminal_row_covered12622)
open OMA.Erdos1052Z11ProductTerminalRows12674 (product_terminal_row_covered12674)
open OMA.Erdos1052Z11ProductTerminalRows12778 (product_terminal_row_covered12778)
open OMA.Erdos1052Z11ProductTerminalRows12962 (product_terminal_row_covered12962)
open OMA.Erdos1052Z11ProductTerminalRows12982 (product_terminal_row_covered12982)
open OMA.Erdos1052Z11ProductTerminalRows13058 (product_terminal_row_covered13058)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The 37 checked product covers exclude the rest of the interval from 11000 through 13079. -/
theorem core45_single_large_nonseed_eleven_ge_13080_at_twenty {n b : ℕ}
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
      13080 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! heHi
  have heLo := core45_single_large_nonseed_eleven_ge_11000_at_twenty h hS hm4 he4 hb hCore
    hCount hG hOne
  have he := core45_eleven_exponent_cases_between_11000_13080
    h hS hm4 he4 hb hCore heLo heHi
  have hRows : ProductTerminalRowsCover (n.factorization 11) := by
    change ProductTerminalRowsCover e
    change e ∈ ([11038, 11042, 11278, 11282, 11302, 11314, 11402, 11422, 11474,
      11602, 11614, 11642, 11678, 11702, 11714, 11734, 11806, 12058,
      12086, 12134, 12146, 12182, 12266, 12326, 12346, 12398, 12406,
      12526, 12542, 12574, 12602, 12622, 12674, 12778, 12962, 12982,
      13058] : List ℕ) at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he <;> rw [he]
    · exact @product_terminal_row_covered11038
    · exact @product_terminal_row_covered11042
    · exact @product_terminal_row_covered11278
    · exact @product_terminal_row_covered11282
    · exact @product_terminal_row_covered11302
    · exact @product_terminal_row_covered11314
    · exact @product_terminal_row_covered11402
    · exact @product_terminal_row_covered11422
    · exact @product_terminal_row_covered11474
    · exact @product_terminal_row_covered11602
    · exact @product_terminal_row_covered11614
    · exact @product_terminal_row_covered11642
    · exact @product_terminal_row_covered11678
    · exact @product_terminal_row_covered11702
    · exact @product_terminal_row_covered11714
    · exact @product_terminal_row_covered11734
    · exact @product_terminal_row_covered11806
    · exact @product_terminal_row_covered12058
    · exact @product_terminal_row_covered12086
    · exact @product_terminal_row_covered12134
    · exact @product_terminal_row_covered12146
    · exact @product_terminal_row_covered12182
    · exact @product_terminal_row_covered12266
    · exact @product_terminal_row_covered12326
    · exact @product_terminal_row_covered12346
    · exact @product_terminal_row_covered12398
    · exact @product_terminal_row_covered12406
    · exact @product_terminal_row_covered12526
    · exact @product_terminal_row_covered12542
    · exact @product_terminal_row_covered12574
    · exact @product_terminal_row_covered12602
    · exact @product_terminal_row_covered12622
    · exact @product_terminal_row_covered12674
    · exact @product_terminal_row_covered12778
    · exact @product_terminal_row_covered12962
    · exact @product_terminal_row_covered12982
    · exact @product_terminal_row_covered13058
  exact core45_terminal_rows_exclude_at_twenty h hS hm4 he4 hb hCore hRows hCount hG hOne

#print axioms core45_single_large_nonseed_eleven_ge_13080_at_twenty

end OMA.Erdos1052Z11ElevenExponentAtLeast13080AtTwenty
