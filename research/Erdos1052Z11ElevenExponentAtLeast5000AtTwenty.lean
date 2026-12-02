import Erdos1052Z11ElevenExponentAtLeast4600AtTwenty
import Erdos1052Z11ElevenCasesBetween4600And5000
import Erdos1052Z11ProductTerminalRows4742
import Erdos1052Z11ProductTerminalRows4946
import Erdos1052Z11ProductTerminalRows4954

namespace OMA.Erdos1052Z11ElevenExponentAtLeast5000AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenExponentAtLeast4600AtTwenty (core45_single_large_nonseed_eleven_ge_4600_at_twenty)
open OMA.Erdos1052Z11ElevenCasesBetween4600And5000 (core45_eleven_exponent_cases_between_4600_5000)
open OMA.Erdos1052Z11ProductTerminalCofactorAtTwenty (ProductTerminalRowsCover)
open OMA.Erdos1052Z11ProductTerminalRowsExcludeAtTwenty (core45_terminal_rows_exclude_at_twenty)
open OMA.Erdos1052Z11ProductTerminalRows4742 (product_terminal_row_covered4742)
open OMA.Erdos1052Z11ProductTerminalRows4946 (product_terminal_row_covered4946)
open OMA.Erdos1052Z11ProductTerminalRows4954 (product_terminal_row_covered4954)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The three checked product covers exclude the rest of the interval below 5000. -/
theorem core45_single_large_nonseed_eleven_ge_5000_at_twenty {n b : ℕ}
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
      5000 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! heHi
  have heLo := core45_single_large_nonseed_eleven_ge_4600_at_twenty h hS hm4 he4 hb hCore
    hCount hG hOne
  have he := core45_eleven_exponent_cases_between_4600_5000
    h hS hm4 he4 hb hCore heLo heHi
  have hRows : ProductTerminalRowsCover (n.factorization 11) := by
    change ProductTerminalRowsCover e
    change e ∈ ([4742, 4946, 4954] : List ℕ) at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he <;> rw [he]
    · exact @product_terminal_row_covered4742
    · exact @product_terminal_row_covered4946
    · exact @product_terminal_row_covered4954
  exact core45_terminal_rows_exclude_at_twenty h hS hm4 he4 hb hCore hRows hCount hG hOne

#print axioms core45_single_large_nonseed_eleven_ge_5000_at_twenty

end OMA.Erdos1052Z11ElevenExponentAtLeast5000AtTwenty
