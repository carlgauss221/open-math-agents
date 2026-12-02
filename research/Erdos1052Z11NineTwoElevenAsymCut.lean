import Erdos1052Z11NineTwoElevenTripleSuccessorBudget
import Erdos1052Z11NineTwoElevenLowerTripleBudget
import Erdos1052Z11NineTwoElevenGap3082
import Erdos1052Z11NineTwoElevenGap3193
import Erdos1052Z11NineTwoElevenAsymArithmetic
import Erdos1052Z11NineTwoElevenAsymNoCongruence

namespace OMA.Erdos1052Z11NineTwoElevenAsymCut

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineTwoElevenCleanTripleCut (core45_nine_two_eleven_two_nonseeds_m_le_6514)
open OMA.Erdos1052Z11NineTwoElevenShortBinaryIndex (nine_two_eleven_short_index_mem)
open OMA.Erdos1052Z11NineTwoElevenCleanTripleBudget (nineTwoElevenShortIndices)
open OMA.Erdos1052Z11NineTwoElevenTripleSuccessorBudget
  (core45_nine_two_eleven_clean_triple_successor_budget)
open OMA.Erdos1052Z11NineTwoElevenLowerTripleBudget (core45_nine_two_eleven_lower_triple_cofactor_gt)
open OMA.Erdos1052Z11NineTwoElevenGap3082 (nine_two_eleven_upper_gap_3082)
open OMA.Erdos1052Z11NineTwoElevenGap3193 (nine_two_eleven_upper_gap_3193)
open OMA.Erdos1052Z11NineTwoElevenAsymArithmetic (two_eleven_asym_arithmetic)
open OMA.Erdos1052Z11NineTwoElevenAsymNoCongruence
  (nine_two_eleven_asym_no_congruence_599 nine_two_eleven_asym_no_congruence_637)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 7200

/-- With two large eleven factors and two large nonseeds, only the first
three half-indices of the short binary catalogue can remain. -/
theorem core45_nine_two_eleven_two_nonseeds_half_cases {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 2 → N.card = 2 →
      m / 2 = 2657 ∨ m / 2 = 2659 ∨ m / 2 = 2699 := by
  intro P T G m e E N hCount hNine hTwoE hTwoN
  let u := m / 2
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let j (p : ℕ) := padicValNat 11 (p + 1)
  let F (sign : Bool) := (if sign then plusBlock u else minusBlock u).primeFactors
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change u = 2657 ∨ u = 2659 ∨ u = 2699
  have hmHi : m ≤ 6514 :=
    core45_nine_two_eleven_two_nonseeds_m_le_6514 h hS hm4 he4 hb hCore
      hCount hNine hTwoE hTwoN
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have huHi : u ≤ 3257 := by dsimp only [u]; omega
  have huMod : u % 8 = 1 ∨ u % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have huIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have huMem : u ∈ nineTwoElevenShortIndices :=
    nine_two_eleven_short_index_mem huIndex huLo (huHi.trans (by decide)) huMod
  have huCases := (by decide +kernel : ∀ t ∈ nineTwoElevenShortIndices,
    t = 2657 ∨ t = 2659 ∨ t = 2699 ∨ t = 2897 ∨ 2971 ≤ t) u huMem
  rcases huCases with h2657 | h2659 | h2699 | huHigh
  · exact Or.inl h2657
  · exact Or.inr (Or.inl h2659)
  · exact Or.inr (Or.inr h2699)
  exfalso
  let spent := if u = 2897 then 710 else 729
  have hSpent : spent ≤ 1688 := by
    dsimp only [spent]
    split <;> decide
  have huLower : 2897 ≤ u := by omega
  have hCost (cf : ℕ → ℕ) (sign : Bool) (hCard : (F sign).card = 3)
      (hClean : ∀ p ∈ F sign, p + 1 = 2 * 11 ^ j p * cf p) :
      2 ^ spent < ∏ p ∈ F sign, cf p :=
    core45_nine_two_eleven_lower_triple_cofactor_gt (cf := cf) h hS hm4 he4 hb hCore
      sign hCount hNine huMem huLower huHi hCard hClean
  obtain ⟨r, y, z, A, D, H, hr, hA, hD, hH, hCap, hBinary, hwHi, hje, hke, heHi,
      hRaw, hy, hz, hR⟩ :=
    core45_nine_two_eleven_clean_triple_successor_budget h hS hm4 he4 hb hCore hSpent
      hCount hNine hTwoE hTwoN hCost
  change m ≤ 1264 + m / 4 + w r at hBinary
  change w r + 386 ≤ m at hwHi
  by_cases hu : u = 2897
  · have hm : m = 5794 := by dsimp only [u] at hu; omega
    have hw : 3082 ≤ w r := by omega
    have hw' : w r ≤ 5408 := by omega
    have hCap' : A * D * H ≤ 2 ^ 978 := by simpa only [spent, if_pos hu] using hCap
    obtain ⟨hl, x, v, hxPos, hxCap, hvPos, hvCap, hMod⟩ :=
      two_eleven_asym_arithmetic (C := 2 ^ 978) (cut := 285) (K := 599) (W := 3082)
        (gap := 13 * 2 ^ 3059) hr hA hD hH hCap' (by decide +kernel) (by decide)
        hw hje hke rfl hRaw hy hz hR (by decide +kernel) (by decide +kernel)
        (nine_two_eleven_upper_gap_3082 heHi he4)
    exact nine_two_eleven_asym_no_congruence_599 hl hw hw' hxPos hxCap hvPos hvCap hMod
  · have huHigh' : 2971 ≤ u := by omega
    have hm : 5942 ≤ m := by dsimp only [u] at huHigh'; omega
    have hw : 3193 ≤ w r := by omega
    have hw' : w r ≤ 6128 := by omega
    have hCap' : A * D * H ≤ 2 ^ 959 := by simpa only [spent, if_neg hu] using hCap
    obtain ⟨hl, x, v, hxPos, hxCap, hvPos, hvCap, hMod⟩ :=
      two_eleven_asym_arithmetic (C := 2 ^ 959) (cut := 280) (K := 637) (W := 3193)
        (gap := 2 ^ 3176) hr hA hD hH hCap' (by decide +kernel) (by decide)
        hw hje hke rfl hRaw hy hz hR (by decide +kernel) (by decide +kernel)
        (nine_two_eleven_upper_gap_3193 heHi he4)
    exact nine_two_eleven_asym_no_congruence_637 hl hw hw' hxPos hxCap hvPos hvCap hMod

/-- The valuation bound obtained by excluding the nine larger half-indices. -/
theorem core45_nine_two_eleven_two_nonseeds_m_le_5398 {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 2 → N.card = 2 → m ≤ 5398 := by
  intro P T G m e E N hCount hNine hTwoE hTwoN
  have hu : m / 2 = 2657 ∨ m / 2 = 2659 ∨ m / 2 = 2699 :=
    core45_nine_two_eleven_two_nonseeds_half_cases h hS hm4 he4 hb hCore
      hCount hNine hTwoE hTwoN
  change m % 4 = 2 at hm4
  omega

#print axioms core45_nine_two_eleven_two_nonseeds_half_cases
#print axioms core45_nine_two_eleven_two_nonseeds_m_le_5398

end OMA.Erdos1052Z11NineTwoElevenAsymCut
