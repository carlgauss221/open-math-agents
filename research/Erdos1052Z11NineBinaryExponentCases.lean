import Erdos1052Z11NineTerminalBinaryShort
import Erdos1052Z11BinarySmallWitnessesThrough1294
import Erdos1052Z11FarBinaryHalfIndexSieve
import Erdos1052Z11BinaryDivisorRows2974
import Erdos1052Z11BinaryDivisorRows8306To8678

namespace OMA.Erdos1052Z11NineBinaryExponentCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11NineTwoElevenCleanTripleBudget (nineTwoElevenShortIndices)
open OMA.Erdos1052Z11NineTwoElevenShortBinaryIndex (nine_two_eleven_short_index_mem)
open OMA.Erdos1052Z11NineTerminalBinaryShort (core45_nine_four_two_three_short_topology)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11BinarySmallWitnessesThrough1294 (binarySmallWitnessHalves)
open OMA.Erdos1052Z11BinaryDivisorRows2974 (binary_seed_wrong_residue_at_6082)
open OMA.Erdos1052Z11BinaryDivisorRows8306To8678
  (binary_seed_small_divisor_at_8306 binary_seed_small_divisor_at_8486
    binary_seed_small_divisor_at_8678)
open private not_dvd_large_prime_product from Erdos1052Z11NearElevenSmallDivisorObstruction
open private witnessTable checkFactor all_factors_checked from Erdos1052Z11FarBinaryHalfIndexSieve
open private witnessRows witness_rows_checked from Erdos1052Z11BinarySmallWitnessesThrough1294

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 9000

private def additionalDivisors : List (ℕ × ℕ) :=
  [(3019, 3034173155873), (3617, 68415036481349), (4211, 424385958647713)]

private def checkDivisor (row : ℕ × ℕ) : Bool :=
  decide (1 < row.2 ∧ row.2 ≤ 10 ^ 45 ∧ row.2 ∣ (2 ^ (2 * row.1) + 1) / 5)

private theorem additional_divisors_checked : additionalDivisors.all checkDivisor = true := by
  decide +kernel

/-- The short catalogue splits into three survivors and indices with a
nontrivial divisor no greater than the large-prime threshold. -/
private theorem small_divisor_or_survivor {u : ℕ}
    (hCatalog : u ∈ nineTwoElevenShortIndices) (hCap : u ≤ 4339) :
    (u = 2657 ∨ u = 2659 ∨ u = 3761) ∨
      ∃ d : ℕ, 1 < d ∧ d ≤ 10 ^ 45 ∧ d ∣ (2 ^ (2 * u) + 1) / 5 := by
  have hCases : ∀ i ∈ nineTwoElevenShortIndices, i ≤ 4339 →
      (i = 2657 ∨ i = 2659 ∨ i = 3761) ∨
      i ∈ binarySmallWitnessHalves ∨ i ∈ witnessTable.map Prod.fst ∨
      i ∈ additionalDivisors.map Prod.fst ∨ i = 3041 ∨ i = 4153 ∨ i = 4243 ∨ i = 4339 := by
    decide +kernel
  rcases hCases u hCatalog hCap with hSurvivor | hOld | hFar | hAdditional | rfl | rfl | rfl | rfl
  · exact Or.inl hSurvivor
  · change u ∈ witnessRows.map Prod.fst at hOld
    obtain ⟨⟨i,d⟩, hRow, hEq⟩ := List.mem_map.mp hOld
    change i = u at hEq
    subst i
    obtain ⟨hd, hBound, hDvd⟩ : 1 < d ∧ d < 25364273089539473407 ∧
        d ∣ (2 ^ (2 * u) + 1) / 5 :=
      of_decide_eq_true (List.all_eq_true.mp witness_rows_checked (u,d) hRow)
    exact Or.inr ⟨d, hd, hBound.le.trans (by decide), hDvd⟩
  · obtain ⟨⟨i,d⟩, hRow, hEq⟩ := List.mem_map.mp hFar
    change i = u at hEq
    subst i
    have hCheck := List.all_eq_true.mp all_factors_checked (u,d) hRow
    change decide (1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * u) + 1) / 5) = true at hCheck
    obtain ⟨hd, hBound, hDvd⟩ := of_decide_eq_true hCheck
    exact Or.inr ⟨d, hd, hBound.le.trans (by decide), hDvd⟩
  · obtain ⟨⟨i,d⟩, hRow, hEq⟩ := List.mem_map.mp hAdditional
    change i = u at hEq
    subst i
    exact Or.inr ⟨d, of_decide_eq_true (List.all_eq_true.mp
      additional_divisors_checked (u,d) hRow)⟩
  · exact Or.inr ⟨27355152184604175317, by decide, by decide, binary_seed_wrong_residue_at_6082.1⟩
  · obtain ⟨d, hd, hBound, hDvd⟩ := binary_seed_small_divisor_at_8306
    exact Or.inr ⟨d, hd, hBound.le.trans (by decide), hDvd⟩
  · obtain ⟨d, hd, hBound, hDvd⟩ := binary_seed_small_divisor_at_8486
    exact Or.inr ⟨d, hd, hBound.le.trans (by decide), hDvd⟩
  · obtain ⟨d, hd, hBound, hDvd⟩ := binary_seed_small_divisor_at_8678
    exact Or.inr ⟨d, hd, hBound.le.trans (by decide), hDvd⟩

/-- With nine large exterior primes and at most twenty exterior primes
in all, the binary exponent belongs to a three-element list. -/
theorem core45_nine_binary_exponent_cases_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    T.card ≤ 20 → G.card = 9 → m = 5314 ∨ m = 5318 ∨ m = 7522 := by
  intro P T G m hCount hNine
  let u := m / 2
  have hm : m = 2 * u := by
    change m % 4 = 2 at hm4
    dsimp only [u]
    omega
  have hmCap : m ≤ 8678 :=
    (core45_nine_four_two_three_short_topology h hS hm4 he4 hb hCore hCount hNine).1
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have huCap : u ≤ 4339 := by omega
  have huMod : u % 8 = 1 ∨ u % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have hIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have hCatalog := nine_two_eleven_short_index_mem hIndex huLo (huCap.trans (by decide)) huMod
  rcases small_divisor_or_survivor hCatalog huCap with hSurvivor | ⟨d, hd, hBound, hDvd⟩
  · omega
  · let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    rw [← hm] at hDvd
    change d ∣ X at hDvd
    have hProduct : (∏ p ∈ B, p) = X :=
      (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
    have hPrime (p : ℕ) (hp : p ∈ B) : p.Prime ∧ 10 ^ 45 < p := by
      obtain ⟨hpT, hpLarge⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp)
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1)), hpLarge⟩
    rw [← hProduct] at hDvd
    exact False.elim (not_dvd_large_prime_product hPrime hd hBound hDvd)

#print axioms core45_nine_binary_exponent_cases_at_twenty

end OMA.Erdos1052Z11NineBinaryExponentCases
