import Erdos1052Z11LateElevenWindowAtTwenty
import Erdos1052Z11ProductTerminalCofactorAtTwenty
import Erdos1052Z11ProductTerminalRows3722
import Erdos1052Z11ProductTerminalRows3746
import Erdos1052Z11ProductTerminalRows3778

namespace OMA.Erdos1052Z11ElevenExponentAtLeast3800AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11LateElevenWindowAtTwenty (core45_exponents_in_late_window_at_twenty)
open OMA.Erdos1052Z11ProductTerminalCofactorAtTwenty
  (ProductTerminalRowsCover core45_terminal_product_contradiction)
open OMA.Erdos1052Z11ProductTerminalRows3722 (product_terminal_row_covered3722)
open OMA.Erdos1052Z11ProductTerminalRows3746 (product_terminal_row_covered3746)
open OMA.Erdos1052Z11ProductTerminalRows3778 (product_terminal_row_covered3778)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The three product certificates exclude the last cases below 3800. -/
theorem core45_single_large_nonseed_eleven_ge_3800_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 3800 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! heHi
  obtain ⟨he, hm⟩ := core45_exponents_in_late_window_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne heHi
  have hRows : ProductTerminalRowsCover e := by
    change e ∈ ([3722, 3746, 3778] : List ℕ) at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he <;> rw [he]
    · exact @product_terminal_row_covered3722
    · exact @product_terminal_row_covered3746
    · exact @product_terminal_row_covered3778
  exact core45_terminal_product_contradiction h hS hm4 he4 hb hCore
    he hm hRows hCount hG hOne

#print axioms core45_single_large_nonseed_eleven_ge_3800_at_twenty

end OMA.Erdos1052Z11ElevenExponentAtLeast3800AtTwenty
