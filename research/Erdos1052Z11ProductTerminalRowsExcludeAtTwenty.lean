import Erdos1052Z11TwoBinaryCasesUniformAtTwenty
import Erdos1052Z11ProductTerminalCofactorOfPacking

namespace OMA.Erdos1052Z11ProductTerminalRowsExcludeAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11TwoBinaryCasesUniformAtTwenty (core45_single_large_nonseed_two_binary_cases_at_twenty)
open OMA.Erdos1052Z11ElevenExponentAtLeast4282AtTwenty (core45_single_large_nonseed_eleven_ge_4282_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11SmallSeedPackingInElevenRange (core45_small_seed_packing_in_eleven_range)
open OMA.Erdos1052Z11ProductTerminalCofactorAtTwenty (ProductTerminalRowsCover)
open OMA.Erdos1052Z11ProductTerminalCofactorOfPacking (core45_terminal_product_contradiction_of_packing)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- Throughout the allowed exponent range, a checked cover for the eleven
exponent excludes the six-large one-nonseed profile. -/
theorem core45_terminal_rows_exclude_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hRows : ProductTerminalRowsCover (n.factorization 11)) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → False := by
  intro P T G m e N hCount hG hOne
  have hm := (core45_single_large_nonseed_two_binary_cases_at_twenty h hS hm4 he4 hb hCore
    hCount hG hOne).1
  have heLo := core45_single_large_nonseed_eleven_ge_4282_at_twenty h hS hm4 he4 hb hCore
    hCount hG hOne
  have heHi := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).2.2
  have hmThree : m = 5314 ∨ m = 5318 ∨ m = 7522 := hm.elim Or.inl (fun h => Or.inr (Or.inl h))
  obtain ⟨_, hKCap, hLLo, _, hK, hW, _, hW2, hW3, hW4, hW5, hTerminal⟩ :=
    core45_small_seed_packing_in_eleven_range h hS hm4 he4 hb hCore heLo heHi hmThree
      hCount hG hOne
  exact core45_terminal_product_contradiction_of_packing h hS hm4 he4 hb hCore
    ((by decide : 175 ≤ 4282).trans heLo) hm hRows hCount hG hOne hKCap hLLo hK hW
    hW2 hW3 hW4 hW5 hTerminal

#print axioms core45_terminal_rows_exclude_at_twenty

end OMA.Erdos1052Z11ProductTerminalRowsExcludeAtTwenty
