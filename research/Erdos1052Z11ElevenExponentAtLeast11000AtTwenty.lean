import Erdos1052Z11ElevenExponentAtLeast9000AtTwenty
import Erdos1052Z11ElevenCasesBetween9000And11000
import Erdos1052Z11ProductTerminalRows9274
import Erdos1052Z11ProductTerminalRows9278
import Erdos1052Z11ProductTerminalRows9314
import Erdos1052Z11ProductTerminalRows9446
import Erdos1052Z11ProductTerminalRows9502
import Erdos1052Z11ProductTerminalRows9574
import Erdos1052Z11ProductTerminalRows9662
import Erdos1052Z11ProductTerminalRows10018
import Erdos1052Z11ProductTerminalRows10042
import Erdos1052Z11ProductTerminalRows10118
import Erdos1052Z11ProductTerminalRows10154
import Erdos1052Z11ProductTerminalRows10162
import Erdos1052Z11ProductTerminalRows10198
import Erdos1052Z11ProductTerminalRows10306
import Erdos1052Z11ProductTerminalRows10342
import Erdos1052Z11ProductTerminalRows10358
import Erdos1052Z11ProductTerminalRows10418
import Erdos1052Z11ProductTerminalRows10454
import Erdos1052Z11ProductTerminalRows10466
import Erdos1052Z11ProductTerminalRows10558
import Erdos1052Z11ProductTerminalRows10594
import Erdos1052Z11ProductTerminalRows10606
import Erdos1052Z11ProductTerminalRows10618
import Erdos1052Z11ProductTerminalRows10666
import Erdos1052Z11ProductTerminalRows10786
import Erdos1052Z11ProductTerminalRows10798
import Erdos1052Z11ProductTerminalRows10862

namespace OMA.Erdos1052Z11ElevenExponentAtLeast11000AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenExponentAtLeast9000AtTwenty (core45_single_large_nonseed_eleven_ge_9000_at_twenty)
open OMA.Erdos1052Z11ElevenCasesBetween9000And11000 (core45_eleven_exponent_cases_between_9000_11000)
open OMA.Erdos1052Z11ProductTerminalCofactorAtTwenty (ProductTerminalRowsCover)
open OMA.Erdos1052Z11ProductTerminalRowsExcludeAtTwenty (core45_terminal_rows_exclude_at_twenty)
open OMA.Erdos1052Z11ProductTerminalRows9274 (product_terminal_row_covered9274)
open OMA.Erdos1052Z11ProductTerminalRows9278 (product_terminal_row_covered9278)
open OMA.Erdos1052Z11ProductTerminalRows9314 (product_terminal_row_covered9314)
open OMA.Erdos1052Z11ProductTerminalRows9446 (product_terminal_row_covered9446)
open OMA.Erdos1052Z11ProductTerminalRows9502 (product_terminal_row_covered9502)
open OMA.Erdos1052Z11ProductTerminalRows9574 (product_terminal_row_covered9574)
open OMA.Erdos1052Z11ProductTerminalRows9662 (product_terminal_row_covered9662)
open OMA.Erdos1052Z11ProductTerminalRows10018 (product_terminal_row_covered10018)
open OMA.Erdos1052Z11ProductTerminalRows10042 (product_terminal_row_covered10042)
open OMA.Erdos1052Z11ProductTerminalRows10118 (product_terminal_row_covered10118)
open OMA.Erdos1052Z11ProductTerminalRows10154 (product_terminal_row_covered10154)
open OMA.Erdos1052Z11ProductTerminalRows10162 (product_terminal_row_covered10162)
open OMA.Erdos1052Z11ProductTerminalRows10198 (product_terminal_row_covered10198)
open OMA.Erdos1052Z11ProductTerminalRows10306 (product_terminal_row_covered10306)
open OMA.Erdos1052Z11ProductTerminalRows10342 (product_terminal_row_covered10342)
open OMA.Erdos1052Z11ProductTerminalRows10358 (product_terminal_row_covered10358)
open OMA.Erdos1052Z11ProductTerminalRows10418 (product_terminal_row_covered10418)
open OMA.Erdos1052Z11ProductTerminalRows10454 (product_terminal_row_covered10454)
open OMA.Erdos1052Z11ProductTerminalRows10466 (product_terminal_row_covered10466)
open OMA.Erdos1052Z11ProductTerminalRows10558 (product_terminal_row_covered10558)
open OMA.Erdos1052Z11ProductTerminalRows10594 (product_terminal_row_covered10594)
open OMA.Erdos1052Z11ProductTerminalRows10606 (product_terminal_row_covered10606)
open OMA.Erdos1052Z11ProductTerminalRows10618 (product_terminal_row_covered10618)
open OMA.Erdos1052Z11ProductTerminalRows10666 (product_terminal_row_covered10666)
open OMA.Erdos1052Z11ProductTerminalRows10786 (product_terminal_row_covered10786)
open OMA.Erdos1052Z11ProductTerminalRows10798 (product_terminal_row_covered10798)
open OMA.Erdos1052Z11ProductTerminalRows10862 (product_terminal_row_covered10862)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The 27 checked product covers exclude the rest of the interval from 9000 through 10999. -/
theorem core45_single_large_nonseed_eleven_ge_11000_at_twenty {n b : ℕ}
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
      11000 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! heHi
  have heLo := core45_single_large_nonseed_eleven_ge_9000_at_twenty h hS hm4 he4 hb hCore
    hCount hG hOne
  have he := core45_eleven_exponent_cases_between_9000_11000
    h hS hm4 he4 hb hCore heLo heHi
  have hRows : ProductTerminalRowsCover (n.factorization 11) := by
    change ProductTerminalRowsCover e
    change e ∈ ([9274, 9278, 9314, 9446, 9502, 9574, 9662, 10018, 10042,
      10118, 10154, 10162, 10198, 10306, 10342, 10358, 10418, 10454,
      10466, 10558, 10594, 10606, 10618, 10666, 10786, 10798, 10862] : List ℕ) at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he <;> rw [he]
    · exact @product_terminal_row_covered9274
    · exact @product_terminal_row_covered9278
    · exact @product_terminal_row_covered9314
    · exact @product_terminal_row_covered9446
    · exact @product_terminal_row_covered9502
    · exact @product_terminal_row_covered9574
    · exact @product_terminal_row_covered9662
    · exact @product_terminal_row_covered10018
    · exact @product_terminal_row_covered10042
    · exact @product_terminal_row_covered10118
    · exact @product_terminal_row_covered10154
    · exact @product_terminal_row_covered10162
    · exact @product_terminal_row_covered10198
    · exact @product_terminal_row_covered10306
    · exact @product_terminal_row_covered10342
    · exact @product_terminal_row_covered10358
    · exact @product_terminal_row_covered10418
    · exact @product_terminal_row_covered10454
    · exact @product_terminal_row_covered10466
    · exact @product_terminal_row_covered10558
    · exact @product_terminal_row_covered10594
    · exact @product_terminal_row_covered10606
    · exact @product_terminal_row_covered10618
    · exact @product_terminal_row_covered10666
    · exact @product_terminal_row_covered10786
    · exact @product_terminal_row_covered10798
    · exact @product_terminal_row_covered10862
  exact core45_terminal_rows_exclude_at_twenty h hS hm4 he4 hb hCore hRows hCount hG hOne

#print axioms core45_single_large_nonseed_eleven_ge_11000_at_twenty

end OMA.Erdos1052Z11ElevenExponentAtLeast11000AtTwenty
