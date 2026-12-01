import Erdos1052Z11SeedIndexDataThrough2558
import Erdos1052Z11BinaryCasesThrough1954
import Erdos1052Z11BinaryHalfModEight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryCasesThrough2558

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open OMA.Erdos1052Z11SeedIndexDataThrough1954 (binaryHalvesThrough1954)
open OMA.Erdos1052Z11BinaryCasesThrough1954 (binary_half_prime_odd_through_1954)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11SixLargeRelativeElevenBound (core45_m_lt_relative_eleven_bound_at_six_large)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
  (binarySurvivors14203 additionalBinarySurvivors14203 core45_binary_half_index_mem_at_six_large)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySurvivors9751 extensionSurvivors)
open OMA.Erdos1052Z11SmallSeedDivisorsAt503And2591 (core45_binary_half_ne_2591)
open OMA.Erdos1052Z11BinaryHalf3041Obstruction (core45_binary_half_ne_3041)
open OMA.Erdos1052Z11BinarySmallWitnessesThrough1294
  (binarySmallWitnessHalves core45_binary_half_not_mem_small_witnesses)
open OMA.Erdos1052Z11BinaryHalves3389And3533Obstructions
  (core45_binary_half_ne_3389 core45_binary_half_ne_3533)
open OMA.Erdos1052Z11BinaryHalf3613Obstruction (core45_binary_half_ne_3613)
open private binary_window_through_1954 from Erdos1052Z11BinaryCasesThrough1954
open private survivorList from Erdos1052Z11FarBinaryHalfIndexSieve

private theorem binary_window_through_2558 {s : ℕ} (hs : s ∈ binarySurvivors14203)
    (hHi : s < 7396) (hMod : s % 8 = 1 ∨ s % 8 = 3) (hSmall : s ∉ binarySmallWitnessHalves)
    (h2591 : s ≠ 2591) (h3041 : s ≠ 3041) (h3389 : s ≠ 3389) (h3533 : s ≠ 3533)
    (h3613 : s ≠ 3613) : s ∈ binaryHalvesThrough2558 := by
  by_cases hEarlier : s < 5811
  · have hOld := binary_window_through_1954 hs hEarlier hSmall h2591 h3041 h3389 h3533 h3613
    exact (by decide +kernel : ∀ t ∈ binaryHalvesThrough1954,
      (t % 8 = 1 ∨ t % 8 = 3) → t ∈ binaryHalvesThrough2558) s hOld hMod
  rw [binarySurvivors14203] at hs
  rcases Finset.mem_union.mp hs with hOld | hNew
  · rw [binarySurvivors9751] at hOld
    rcases Finset.mem_union.mp hOld with hLegacy | hExt
    · have hOriginal : s ∈ survivorList :=
        List.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hLegacy).1).1
      have hChecked : (survivorList.all fun t => decide (t < 5811)) = true := by decide +kernel
      exact (hEarlier (of_decide_eq_true (List.all_eq_true.mp hChecked s hOriginal))).elim
    · have hChecked : (extensionSurvivors.all fun t =>
          decide (t < 7396 → (t % 8 = 1 ∨ t % 8 = 3) → t ∈ binaryHalvesThrough2558)) = true := by
        decide +kernel
      exact (of_decide_eq_true (List.all_eq_true.mp hChecked s (List.mem_toFinset.mp hExt))) hHi hMod
  · have hStart : (additionalBinarySurvivors14203.all fun t => decide (7396 ≤ t)) = true := by
      decide +kernel
    exact (hHi.not_ge (of_decide_eq_true
      (List.all_eq_true.mp hStart s (List.mem_toFinset.mp hNew)))).elim

/-- The relative bound and the restriction modulo eight leave twenty-nine
binary half-indices through eleven exponent 2558. -/
theorem core45_binary_half_mem_through_2558_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 2558) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → padicValNat 2 n / 2 ∈ binaryHalvesThrough2558 := by
  dsimp only
  intro hCount hG
  have hmRel := core45_m_lt_relative_eleven_bound_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hMod := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  dsimp only at hMod
  exact binary_window_through_2558
    (core45_binary_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG) (by omega) hMod
    (core45_binary_half_not_mem_small_witnesses h hS hm4 he4 hb hCore)
    (core45_binary_half_ne_2591 h hS hm4 he4 hb hCore)
    (core45_binary_half_ne_3041 h hS hm4 he4 hb hCore)
    (core45_binary_half_ne_3389 h hS hm4 he4 hb hCore)
    (core45_binary_half_ne_3533 h hS hm4 he4 hb hCore)
    (core45_binary_half_ne_3613 h hS hm4 he4 hb hCore)

/-- Every retained binary half-index is an odd prime. -/
theorem binary_half_prime_odd_through_2558 {s : ℕ} (hs : s ∈ binaryHalvesThrough2558) :
    s.Prime ∧ Odd s := by
  have hCases := (by decide +kernel : ∀ k ∈ binaryHalvesThrough2558,
    k ∈ binaryHalvesThrough1954 ∨ k ∈ binaryHalvesThrough2558.drop 12) s hs
  rcases hCases with hOld | hNew
  · exact binary_half_prime_odd_through_1954 hOld
  · change s ∈ ([5827, 5939, 6067, 6163, 6299, 6323, 6529, 6553, 6563,
      6569, 6619, 6691, 6961, 7211, 7219, 7243, 7321] : List ℕ) at hNew
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hNew
    rcases hNew with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel⟩

/-- The relative exponent bound retains 103 pairs in this window. -/
theorem binary_eleven_pair_count_through_2558 :
    (([2362, 2446, 2458, 2558] : List ℕ).flatMap (fun e =>
      (binaryHalvesThrough2558.filter (fun s => decide (2 * s < 3 * (455 + 7 * e / 4)))).map
        (fun s => (e, s)))).length = 103 := by decide +kernel

#print axioms core45_binary_half_mem_through_2558_at_six_large
#print axioms binary_half_prime_odd_through_2558
#print axioms binary_eleven_pair_count_through_2558

end OMA.Erdos1052Z11BinaryCasesThrough2558
