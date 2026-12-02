import Erdos1052Z11NineThreeElevenMiddleClose
import Erdos1052Z11NineThreeElevenEarlyCofactorData
import Erdos1052Z11NineThreeElevenEarlyArithmetic
import Erdos1052Z11NineThreeElevenEarlyGaps
import Erdos1052Z11NineThreeElevenEarlyNoCongruence

namespace OMA.Erdos1052Z11NineThreeElevenClose

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineThreeElevenMiddleClose (core45_nine_three_eleven_two_nonseeds_m_lt_8314)
open OMA.Erdos1052Z11NineThreeElevenEarlyCofactorData (core45_nine_three_eleven_early_cofactor_data)
open OMA.Erdos1052Z11NineThreeElevenEarlyArithmetic
  (three_eleven_early_arithmetic_203 three_eleven_early_arithmetic_253)
open OMA.Erdos1052Z11NineThreeElevenEarlyGaps
  (nine_three_eleven_upper_gap_2742 nine_three_eleven_upper_gap_3102)
open OMA.Erdos1052Z11NineThreeElevenEarlyNoCongruence
  (nine_three_eleven_early_no_congruence_184 nine_three_eleven_early_no_congruence_547
    nine_three_eleven_early_no_congruence_207 nine_three_eleven_early_no_congruence_614)
open OMA.Erdos1052Z11NineTwoElevenFinalClose (core45_nine_four_binary_allocations)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 450000

/-- The allocation with three large eleven factors and two large nonseed
primes is impossible in either nine-large profile at twenty exteriors. -/
theorem core45_nine_three_eleven_two_nonseeds_impossible {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → E.card = 3 → N.card = 2 → False := by
  intro P T G m e E N hCount hNine hE hN
  change e % 4 = 2 at he4
  have hmHi := core45_nine_three_eleven_two_nonseeds_m_lt_8314 h hS hm4 he4 hb hCore
    hCount hNine hE hN
  obtain ⟨r, y, z, t, A, D, H, F, hyPos, hzPos, htPos, hA, hD, hH, hF,
      hGroups, hOrder, hje, hke, hhe, heHi, hRaw, hy, hz, ht, hR⟩ :=
    core45_nine_three_eleven_early_cofactor_data h hS hm4 he4 hb hCore hCount hNine hE hN hmHi
  rcases hGroups with ⟨hCap, hwLo, hwHi⟩ | ⟨hCap, hwLo, hwHi⟩
  · rcases three_eleven_early_arithmetic_203 hyPos hzPos htPos hA hD hH hF hCap
        hOrder hje hke hhe hwLo hRaw hy hz ht hR (nine_three_eleven_upper_gap_2742 heHi he4) with
      ⟨hl, x, v, hxPos, hxCap, hvPos, hvCap, hMod⟩ | ⟨hl, x, v, hxPos, hxCap, hvPos, hvCap, hMod⟩
    · exact nine_three_eleven_early_no_congruence_184 hl hwLo hwHi hxPos hxCap hvPos hvCap hMod
    · exact nine_three_eleven_early_no_congruence_547 hl hwLo hwHi hxPos hxCap hvPos hvCap hMod
  · rcases three_eleven_early_arithmetic_253 hyPos hzPos htPos hA hD hH hF hCap
        hOrder hje hke hhe hwLo hRaw hy hz ht hR (nine_three_eleven_upper_gap_3102 heHi he4) with
      ⟨hl, x, v, hxPos, hxCap, hvPos, hvCap, hMod⟩ | ⟨hl, x, v, hxPos, hxCap, hvPos, hvCap, hMod⟩
    · exact nine_three_eleven_early_no_congruence_207 hl hwLo hwHi hxPos hxCap hvPos hvCap hMod
    · exact nine_three_eleven_early_no_congruence_614 hl hwLo hwHi hxPos hxCap hvPos hvCap hMod

/-- The nine large exteriors split into four binary factors, two eleven
factors, and three nonseed primes. -/
theorem core45_nine_only_four_two_three {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → (B.card, E.card, N.card) = (4, 2, 3) := by
  intro P T G m e B E N hCount hNine
  rcases core45_nine_four_binary_allocations h hS hm4 he4 hb hCore hCount hNine with hLeft | hRight
  · exact hLeft
  · change (B.card, E.card, N.card) = (4, 3, 2) at hRight
    simp only [Prod.mk.injEq] at hRight
    exact (core45_nine_three_eleven_two_nonseeds_impossible h hS hm4 he4 hb hCore
      hCount hNine hRight.2.1 hRight.2.2).elim

#print axioms core45_nine_three_eleven_two_nonseeds_impossible
#print axioms core45_nine_only_four_two_three

end OMA.Erdos1052Z11NineThreeElevenClose
