import Erdos1052Z11ElevenExponentAtLeast3800AtTwenty
import Erdos1052Z11ElevenCasesBetween3800And4000
import Erdos1052Z11BinaryCasesAfter3800
import Erdos1052Z11ExcludeBinary7522After3800AtTwenty
import Erdos1052Z11ProductTerminalCofactorAfter3800
import Erdos1052Z11ProductTerminalRows3862
import Erdos1052Z11ProductTerminalRows3898
import Erdos1052Z11ProductTerminalRows3902

namespace OMA.Erdos1052Z11ElevenExponentAtLeast4000AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenExponentAtLeast3800AtTwenty (core45_single_large_nonseed_eleven_ge_3800_at_twenty)
open OMA.Erdos1052Z11ElevenCasesBetween3800And4000 (core45_eleven_exponent_cases_between_3800_4000)
open OMA.Erdos1052Z11BinaryCasesAfter3800 (core45_binary_cases_after_3800_at_twenty)
open OMA.Erdos1052Z11ExcludeBinary7522After3800AtTwenty (core45_binary_exponent_ne_7522_after_3800_at_twenty)
open OMA.Erdos1052Z11ProductTerminalCofactorAtTwenty (ProductTerminalRowsCover)
open OMA.Erdos1052Z11ProductTerminalCofactorAfter3800 (core45_terminal_product_contradiction_after_3800)
open OMA.Erdos1052Z11ProductTerminalRows3862 (product_terminal_row_covered3862)
open OMA.Erdos1052Z11ProductTerminalRows3898 (product_terminal_row_covered3898)
open OMA.Erdos1052Z11ProductTerminalRows3902 (product_terminal_row_covered3902)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- Small divisors, the combined successor budget, and three product certificates
exclude every remaining eleven exponent below 4000. -/
theorem core45_single_large_nonseed_eleven_ge_4000_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 4000 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! heHi
  have heLo := core45_single_large_nonseed_eleven_ge_3800_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  have he := core45_eleven_exponent_cases_between_3800_4000
    h hS hm4 he4 hb hCore heLo heHi
  have heCases : e = 3862 ∨ e = 3898 ∨ e = 3902 := by
    change e ∈ ([3862, 3898, 3902] : List ℕ) at he
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using he
  have hm := (core45_binary_cases_after_3800_at_twenty h hS hm4 he4 hb hCore heCases
    hCount hG hOne).1
  have hmNe := core45_binary_exponent_ne_7522_after_3800_at_twenty
    h hS hm4 he4 hb hCore he hCount hG hOne
  change m = 5314 ∨ m = 5318 ∨ m = 7522 at hm
  change m ≠ 7522 at hmNe
  have hmCases : m = 5314 ∨ m = 5318 := by omega
  have hRows : ProductTerminalRowsCover e := by
    rcases heCases with he | he | he <;> rw [he]
    · exact @product_terminal_row_covered3862
    · exact @product_terminal_row_covered3898
    · exact @product_terminal_row_covered3902
  exact core45_terminal_product_contradiction_after_3800
    h hS hm4 he4 hb hCore he hmCases hRows hCount hG hOne

#print axioms core45_single_large_nonseed_eleven_ge_4000_at_twenty

end OMA.Erdos1052Z11ElevenExponentAtLeast4000AtTwenty
