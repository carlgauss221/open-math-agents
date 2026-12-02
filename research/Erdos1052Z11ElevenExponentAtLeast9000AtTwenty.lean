import Erdos1052Z11ElevenExponentAtLeast7000AtTwenty
import Erdos1052Z11ElevenCasesBetween7000And9000
import Erdos1052Z11ProductTerminalRows7034
import Erdos1052Z11ProductTerminalRows7142
import Erdos1052Z11ProductTerminalRows7186
import Erdos1052Z11ProductTerminalRows7342
import Erdos1052Z11ProductTerminalRows7346
import Erdos1052Z11ProductTerminalRows7838
import Erdos1052Z11ProductTerminalRows7846
import Erdos1052Z11ProductTerminalRows7862
import Erdos1052Z11ProductTerminalRows8186
import Erdos1052Z11ProductTerminalRows8222
import Erdos1052Z11ProductTerminalRows8258
import Erdos1052Z11ProductTerminalRows8318
import Erdos1052Z11ProductTerminalRows8354
import Erdos1052Z11ProductTerminalRows8402
import Erdos1052Z11ProductTerminalRows8458
import Erdos1052Z11ProductTerminalRows8462
import Erdos1052Z11ProductTerminalRows8506
import Erdos1052Z11ProductTerminalRows8578
import Erdos1052Z11ProductTerminalRows8654
import Erdos1052Z11ProductTerminalRows8678
import Erdos1052Z11ProductTerminalRows8714
import Erdos1052Z11ProductTerminalRows8726
import Erdos1052Z11ProductTerminalRows8782
import Erdos1052Z11ProductTerminalRows8842
import Erdos1052Z11ProductTerminalRows8902
import Erdos1052Z11ProductTerminalRows8966

namespace OMA.Erdos1052Z11ElevenExponentAtLeast9000AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenExponentAtLeast7000AtTwenty (core45_single_large_nonseed_eleven_ge_7000_at_twenty)
open OMA.Erdos1052Z11ElevenCasesBetween7000And9000 (core45_eleven_exponent_cases_between_7000_9000)
open OMA.Erdos1052Z11ProductTerminalCofactorAtTwenty (ProductTerminalRowsCover)
open OMA.Erdos1052Z11ProductTerminalRowsExcludeAtTwenty (core45_terminal_rows_exclude_at_twenty)
open OMA.Erdos1052Z11ProductTerminalRows7034 (product_terminal_row_covered7034)
open OMA.Erdos1052Z11ProductTerminalRows7142 (product_terminal_row_covered7142)
open OMA.Erdos1052Z11ProductTerminalRows7186 (product_terminal_row_covered7186)
open OMA.Erdos1052Z11ProductTerminalRows7342 (product_terminal_row_covered7342)
open OMA.Erdos1052Z11ProductTerminalRows7346 (product_terminal_row_covered7346)
open OMA.Erdos1052Z11ProductTerminalRows7838 (product_terminal_row_covered7838)
open OMA.Erdos1052Z11ProductTerminalRows7846 (product_terminal_row_covered7846)
open OMA.Erdos1052Z11ProductTerminalRows7862 (product_terminal_row_covered7862)
open OMA.Erdos1052Z11ProductTerminalRows8186 (product_terminal_row_covered8186)
open OMA.Erdos1052Z11ProductTerminalRows8222 (product_terminal_row_covered8222)
open OMA.Erdos1052Z11ProductTerminalRows8258 (product_terminal_row_covered8258)
open OMA.Erdos1052Z11ProductTerminalRows8318 (product_terminal_row_covered8318)
open OMA.Erdos1052Z11ProductTerminalRows8354 (product_terminal_row_covered8354)
open OMA.Erdos1052Z11ProductTerminalRows8402 (product_terminal_row_covered8402)
open OMA.Erdos1052Z11ProductTerminalRows8458 (product_terminal_row_covered8458)
open OMA.Erdos1052Z11ProductTerminalRows8462 (product_terminal_row_covered8462)
open OMA.Erdos1052Z11ProductTerminalRows8506 (product_terminal_row_covered8506)
open OMA.Erdos1052Z11ProductTerminalRows8578 (product_terminal_row_covered8578)
open OMA.Erdos1052Z11ProductTerminalRows8654 (product_terminal_row_covered8654)
open OMA.Erdos1052Z11ProductTerminalRows8678 (product_terminal_row_covered8678)
open OMA.Erdos1052Z11ProductTerminalRows8714 (product_terminal_row_covered8714)
open OMA.Erdos1052Z11ProductTerminalRows8726 (product_terminal_row_covered8726)
open OMA.Erdos1052Z11ProductTerminalRows8782 (product_terminal_row_covered8782)
open OMA.Erdos1052Z11ProductTerminalRows8842 (product_terminal_row_covered8842)
open OMA.Erdos1052Z11ProductTerminalRows8902 (product_terminal_row_covered8902)
open OMA.Erdos1052Z11ProductTerminalRows8966 (product_terminal_row_covered8966)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The 26 checked product covers exclude the rest of the interval from 7000 through 8999. -/
theorem core45_single_large_nonseed_eleven_ge_9000_at_twenty {n b : ℕ}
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
      9000 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! heHi
  have heLo := core45_single_large_nonseed_eleven_ge_7000_at_twenty h hS hm4 he4 hb hCore
    hCount hG hOne
  have he := core45_eleven_exponent_cases_between_7000_9000
    h hS hm4 he4 hb hCore heLo heHi
  have hRows : ProductTerminalRowsCover (n.factorization 11) := by
    change ProductTerminalRowsCover e
    change e ∈ ([7034, 7142, 7186, 7342, 7346, 7838, 7846, 7862, 8186,
      8222, 8258, 8318, 8354, 8402, 8458, 8462, 8506, 8578,
      8654, 8678, 8714, 8726, 8782, 8842, 8902, 8966] : List ℕ) at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he <;> rw [he]
    · exact @product_terminal_row_covered7034
    · exact @product_terminal_row_covered7142
    · exact @product_terminal_row_covered7186
    · exact @product_terminal_row_covered7342
    · exact @product_terminal_row_covered7346
    · exact @product_terminal_row_covered7838
    · exact @product_terminal_row_covered7846
    · exact @product_terminal_row_covered7862
    · exact @product_terminal_row_covered8186
    · exact @product_terminal_row_covered8222
    · exact @product_terminal_row_covered8258
    · exact @product_terminal_row_covered8318
    · exact @product_terminal_row_covered8354
    · exact @product_terminal_row_covered8402
    · exact @product_terminal_row_covered8458
    · exact @product_terminal_row_covered8462
    · exact @product_terminal_row_covered8506
    · exact @product_terminal_row_covered8578
    · exact @product_terminal_row_covered8654
    · exact @product_terminal_row_covered8678
    · exact @product_terminal_row_covered8714
    · exact @product_terminal_row_covered8726
    · exact @product_terminal_row_covered8782
    · exact @product_terminal_row_covered8842
    · exact @product_terminal_row_covered8902
    · exact @product_terminal_row_covered8966
  exact core45_terminal_rows_exclude_at_twenty h hS hm4 he4 hb hCore hRows hCount hG hOne

#print axioms core45_single_large_nonseed_eleven_ge_9000_at_twenty

end OMA.Erdos1052Z11ElevenExponentAtLeast9000AtTwenty
