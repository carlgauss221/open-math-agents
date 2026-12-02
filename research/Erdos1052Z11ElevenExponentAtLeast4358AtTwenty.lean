import Erdos1052Z11ElevenCasesBetween4000And4300
import Erdos1052Z11ElevenCasesBetween4300And4600
import Erdos1052Z11ProductTerminalRows4282
import Erdos1052Z11ProductTerminalRowsExcludeAtTwenty

namespace OMA.Erdos1052Z11ElevenExponentAtLeast4358AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenCasesBetween4000And4300 (core45_eleven_exponent_cases_between_4000_4300)
open OMA.Erdos1052Z11ElevenCasesBetween4300And4600 (core45_eleven_exponent_cases_between_4300_4600)
open OMA.Erdos1052Z11ElevenExponentAtLeast4282AtTwenty (core45_single_large_nonseed_eleven_ge_4282_at_twenty)
open OMA.Erdos1052Z11ProductTerminalCofactorAtTwenty (ProductTerminalRowsCover)
open OMA.Erdos1052Z11ProductTerminalRows4282 (product_terminal_row_covered4282)
open OMA.Erdos1052Z11ProductTerminalRowsExcludeAtTwenty (core45_terminal_rows_exclude_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The terminal product excludes 4282, and the next small-divisor sieve
leaves four cases below 4600. -/
theorem core45_single_large_nonseed_eleven_ge_4358_at_twenty {n b : ℕ}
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
      4358 ≤ e ∧ (e < 4600 → e ∈ ([4358, 4406, 4414, 4594] : List ℕ)) := by
  intro P T G m e N hCount hG hOne
  have he4282 : 4282 ≤ e := core45_single_large_nonseed_eleven_ge_4282_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  have hNo : e ≠ 4282 := by
    intro he
    have hRows : ProductTerminalRowsCover (n.factorization 11) := by
      change ProductTerminalRowsCover e
      rw [he]
      exact @product_terminal_row_covered4282
    exact core45_terminal_rows_exclude_at_twenty h hS hm4 he4 hb hCore hRows hCount hG hOne
  have he4300 : 4300 ≤ e := by
    by_contra! heHi
    exact hNo (core45_eleven_exponent_cases_between_4000_4300 h hS hm4 he4 hb hCore
      ((by decide : 4000 ≤ 4282).trans he4282) heHi)
  have hNext : e < 4600 → e ∈ ([4358, 4406, 4414, 4594] : List ℕ) :=
    core45_eleven_exponent_cases_between_4300_4600 h hS hm4 he4 hb hCore he4300
  refine ⟨?_, hNext⟩
  by_contra! heHi
  have h := hNext (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

#print axioms core45_single_large_nonseed_eleven_ge_4358_at_twenty

end OMA.Erdos1052Z11ElevenExponentAtLeast4358AtTwenty
