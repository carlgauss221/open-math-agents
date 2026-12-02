import Erdos1052Z11NineTwoElevenFinalCofactorData
import Erdos1052Z11NineTwoElevenFinalNoCongruence
import Erdos1052Z11NineTwoElevenGap2742
import Erdos1052Z11NineTwoElevenGap2745
import Erdos1052Z11NineTwoElevenGap2805

namespace OMA.Erdos1052Z11NineTwoElevenFinalClose

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineTwoElevenAsymCut (core45_nine_two_eleven_two_nonseeds_half_cases)
open OMA.Erdos1052Z11NineTwoElevenFinalCofactorData
  (finalElevenCofactorExponent core45_nine_two_eleven_final_cofactor_data)
open OMA.Erdos1052Z11NineTwoElevenAsymArithmetic (two_eleven_asym_arithmetic)
open OMA.Erdos1052Z11NineTwoElevenGap2742 (nine_two_eleven_upper_gap_2742)
open OMA.Erdos1052Z11NineTwoElevenGap2745 (nine_two_eleven_upper_gap_2745)
open OMA.Erdos1052Z11NineTwoElevenGap2805 (nine_two_eleven_upper_gap_2805)
open OMA.Erdos1052Z11NineTwoElevenFinalNoCongruence
  (nine_two_eleven_final_no_congruence_532 nine_two_eleven_final_no_congruence_534
    nine_two_eleven_final_no_congruence_554)
open OMA.Erdos1052Z11NineElevenSourceAndFloor (core45_nine_eleven_source_and_floor)

set_option Elab.async false
set_option maxRecDepth 21000
set_option maxHeartbeats 21000000
set_option exponentiation.threshold 7500

/-- Two large eleven factors and two large nonseeds are impossible among
nine large exteriors when the total exterior cardinality is at most twenty. -/
theorem core45_nine_exclude_two_eleven_two_nonseeds {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 2 → N.card = 2 → False := by
  intro P T G m e E N hCount hNine hE hN
  let u := m / 2
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have huCases : u = 2657 ∨ u = 2659 ∨ u = 2699 :=
    core45_nine_two_eleven_two_nonseeds_half_cases h hS hm4 he4 hb hCore hCount hNine hE hN
  obtain ⟨r, y, z, A, D, H, hr, hA, hD, hH, hCap, hBinary, hwHi, hje, hke, heHi,
      hRaw, hy, hz, hR⟩ :=
    core45_nine_two_eleven_final_cofactor_data h hS hm4 he4 hb hCore hCount hNine hE hN huCases
  change A * D * H ≤ 2 ^ finalElevenCofactorExponent u at hCap
  change m ≤ 1244 + m / 4 + w r at hBinary
  change w r + 386 ≤ m at hwHi
  rcases huCases with hu | hu | hu
  · have hm : m = 5314 := by dsimp only [u] at hu; omega
    have hw : 2742 ≤ w r := by omega
    have hw' : w r ≤ 4928 := by omega
    have hCap' : A * D * H ≤ 2 ^ 867 := by simpa [hu, finalElevenCofactorExponent] using hCap
    obtain ⟨hl, x, v, hxPos, hxCap, hvPos, hvCap, hMod⟩ :=
      two_eleven_asym_arithmetic (C := 2 ^ 867) (cut := 253) (K := 532) (W := 2742)
        (gap := 2 ^ 2722) hr hA hD hH hCap' (by decide +kernel) (by decide)
        hw hje hke rfl hRaw hy hz hR (by decide +kernel) (by decide +kernel)
        (nine_two_eleven_upper_gap_2742 heHi he4)
    exact nine_two_eleven_final_no_congruence_532 hl hw hw' hxPos hxCap hvPos hvCap hMod
  · have hm : m = 5318 := by dsimp only [u] at hu; omega
    have hw : 2745 ≤ w r := by omega
    have hw' : w r ≤ 4932 := by omega
    have hCap' : A * D * H ≤ 2 ^ 866 := by simpa [hu, finalElevenCofactorExponent] using hCap
    obtain ⟨hl, x, v, hxPos, hxCap, hvPos, hvCap, hMod⟩ :=
      two_eleven_asym_arithmetic (C := 2 ^ 866) (cut := 253) (K := 534) (W := 2745)
        (gap := 2 ^ 2728) hr hA hD hH hCap' (by decide +kernel) (by decide)
        hw hje hke rfl hRaw hy hz hR (by decide +kernel) (by decide +kernel)
        (nine_two_eleven_upper_gap_2745 heHi he4)
    exact nine_two_eleven_final_no_congruence_534 hl hw hw' hxPos hxCap hvPos hvCap hMod
  · have hm : m = 5398 := by dsimp only [u] at hu; omega
    have hw : 2805 ≤ w r := by omega
    have hw' : w r ≤ 5012 := by omega
    have hCap' : A * D * H ≤ 2 ^ 855 := by simpa [hu, finalElevenCofactorExponent] using hCap
    obtain ⟨hl, x, v, hxPos, hxCap, hvPos, hvCap, hMod⟩ :=
      two_eleven_asym_arithmetic (C := 2 ^ 855) (cut := 250) (K := 554) (W := 2805)
        (gap := 2 ^ 2785) hr hA hD hH hCap' (by decide +kernel) (by decide)
        hw hje hke rfl hRaw hy hz hR (by decide +kernel) (by decide +kernel)
        (nine_two_eleven_upper_gap_2805 heHi he4)
    exact nine_two_eleven_final_no_congruence_554 hl hw hw' hxPos hxCap hvPos hvCap hMod

/-- At nine large exteriors the two surviving allocations both have four
large binary factors, and differ in the counts on the eleven side. -/
theorem core45_nine_four_binary_allocations {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 →
      (B.card, E.card, N.card) = (4, 2, 3) ∨ (B.card, E.card, N.card) = (4, 3, 2) := by
  intro P T G m e B E N hCount hNine
  rcases (core45_nine_eleven_source_and_floor h hS hm4 he4 hb hCore hCount hNine).1 with
    hFirst | hSecond | hClosed
  · exact Or.inl hFirst
  · exact Or.inr hSecond
  · change (B.card, E.card, N.card) = (5, 2, 2) at hClosed
    simp only [Prod.mk.injEq] at hClosed
    exact (core45_nine_exclude_two_eleven_two_nonseeds h hS hm4 he4 hb hCore
      hCount hNine hClosed.2.1 hClosed.2.2).elim

#print axioms core45_nine_exclude_two_eleven_two_nonseeds
#print axioms core45_nine_four_binary_allocations

end OMA.Erdos1052Z11NineTwoElevenFinalClose
