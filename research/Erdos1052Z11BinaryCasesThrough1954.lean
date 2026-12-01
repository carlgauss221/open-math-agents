import Erdos1052Z11SeedIndexDataThrough1954
import Erdos1052Z11BinaryCasesThrough1726
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryCasesThrough1954

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedIndexDataThrough1954 (binaryHalvesThrough1954)
open OMA.Erdos1052Z11SeedIndexDataThrough1726 (binaryHalvesThrough1726)
open OMA.Erdos1052Z11BinaryCasesThrough1726 (binary_half_prime_odd_through_1726)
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
open private binary_window_through_1726 from Erdos1052Z11BinaryCasesThrough1726
open private survivorList from Erdos1052Z11FarBinaryHalfIndexSieve

private theorem binary_window_through_1954 {s : ℕ} (hs : s ∈ binarySurvivors14203)
    (hHi : s < 5811) (hSmall : s ∉ binarySmallWitnessHalves)
    (h2591 : s ≠ 2591) (h3041 : s ≠ 3041) (h3389 : s ≠ 3389) (h3533 : s ≠ 3533)
    (h3613 : s ≠ 3613) : s ∈ binaryHalvesThrough1954 := by
  by_cases hEarlier : s < 5034
  · have hOld := binary_window_through_1726 hs hEarlier hSmall h2591 h3041 h3389 h3533 h3613
    exact (by decide +kernel : ∀ t ∈ binaryHalvesThrough1726, t ∈ binaryHalvesThrough1954) s hOld
  rw [binarySurvivors14203] at hs
  rcases Finset.mem_union.mp hs with hOld | hNew
  · rw [binarySurvivors9751] at hOld
    rcases Finset.mem_union.mp hOld with hLegacy | hExt
    · have hOriginal : s ∈ survivorList :=
        List.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hLegacy).1).1
      have hChecked : (survivorList.all fun t => decide (t < 5034)) = true := by decide +kernel
      exact (hEarlier (of_decide_eq_true (List.all_eq_true.mp hChecked s hOriginal))).elim
    · have hChecked : (extensionSurvivors.all fun t =>
          decide (t < 5811 → t ∈ binaryHalvesThrough1954)) = true := by decide +kernel
      exact (of_decide_eq_true (List.all_eq_true.mp hChecked s (List.mem_toFinset.mp hExt))) hHi
  · have hStart : (additionalBinarySurvivors14203.all fun t => decide (5811 ≤ t)) = true := by
      decide +kernel
    exact (hHi.not_ge (of_decide_eq_true
      (List.all_eq_true.mp hStart s (List.mem_toFinset.mp hNew)))).elim

/-- The relative exponent bound and existing binary exclusions leave thirty
possible binary half-indices through eleven exponent 1954. -/
theorem core45_binary_half_mem_through_1954_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1954) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → padicValNat 2 n / 2 ∈ binaryHalvesThrough1954 := by
  dsimp only
  intro hCount hG
  have hmRel := core45_m_lt_relative_eleven_bound_at_six_large h hS hm4 he4 hb hCore hCount hG
  exact binary_window_through_1954
    (core45_binary_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG) (by omega)
    (core45_binary_half_not_mem_small_witnesses h hS hm4 he4 hb hCore)
    (core45_binary_half_ne_2591 h hS hm4 he4 hb hCore)
    (core45_binary_half_ne_3041 h hS hm4 he4 hb hCore)
    (core45_binary_half_ne_3389 h hS hm4 he4 hb hCore)
    (core45_binary_half_ne_3533 h hS hm4 he4 hb hCore)
    (core45_binary_half_ne_3613 h hS hm4 he4 hb hCore)

/-- All indices in the enlarged binary catalog are odd primes. -/
theorem binary_half_prime_odd_through_1954 {s : ℕ} (hs : s ∈ binaryHalvesThrough1954) :
    s.Prime ∧ Odd s := by
  have hCases := (by decide +kernel : ∀ k ∈ binaryHalvesThrough1954,
    k ∈ binaryHalvesThrough1726 ∨ k ∈ binaryHalvesThrough1954.drop 19) s hs
  rcases hCases with hOld | hNew
  · exact binary_half_prime_odd_through_1726 hOld
  · change s ∈ ([5081, 5101, 5147, 5227, 5279, 5323, 5381, 5399, 5419, 5471, 5479] : List ℕ) at hNew
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hNew
    rcases hNew with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel⟩

/-- The relative exponent bound retains sixty pairs from the two catalogs. -/
theorem binary_eleven_pair_count_through_1954 :
    (([1906, 1954] : List ℕ).flatMap (fun e =>
      (binaryHalvesThrough1954.filter (fun s => decide (2 * s < 3 * (455 + 7 * e / 4)))).map
        (fun s => (e, s)))).length = 60 := by decide +kernel

#print axioms core45_binary_half_mem_through_1954_at_six_large
#print axioms binary_half_prime_odd_through_1954
#print axioms binary_eleven_pair_count_through_1954

end OMA.Erdos1052Z11BinaryCasesThrough1954
