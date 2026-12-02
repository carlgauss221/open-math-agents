import Erdos1052Z11SixLargeSophie486Checks
import Erdos1052Z11ThreeBinarySuccessorWeights486
import Erdos1052Z11BinaryExclusionsFromSeedDivisors2974
import Erdos1052Z11BinaryDivisor6502
import Erdos1052Z11BinaryDivisor8038

namespace OMA.Erdos1052Z11SixLargeBinaryCap8050

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11UpperBinarySophieData (upperBinarySophieA upperBinarySophieB)
open OMA.Erdos1052Z11Core45SixLargeIndexCases
  (sixLargeAtTwentyBinaryHalfIndices core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SixLargeSophie486 (six_large_sophie486_checks)
open OMA.Erdos1052Z11ThreeBinarySuccessorWeights486
  (three_binary_successor_eleven_power_le_486)
open OMA.Erdos1052Z11BinaryExclusionsFromSeedDivisors2974
  (binaryExponentsExcludedByDivisors2974 core45_binary_exponents_excluded_by_seed_divisors_2974)
open OMA.Erdos1052Z11BinaryDivisor6502 (core45_binary_exponent_ne_6502)
open OMA.Erdos1052Z11BinaryDivisor8038 (core45_binary_exponent_ne_8038)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 3700

/-- With three large binary factors, their successor eleven power has
growth bounded by the size of just one normalized binary block. -/
theorem core45_three_binary_successor_power_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 20 → G.card = 6 → B.card = 3 →
      (11 : ℕ) ^ (∑ p ∈ B, padicValNat 11 (p + 1)) ≤ 11 ^ 485 * 2 ^ (m / 2 + 3) := by
  intro P T G m B hCount hG hB
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let s := m / 2
  let A := upperBinarySophieA s
  let D := upperBinarySophieB s
  have hs := (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).1
  obtain ⟨hX, hA, hD⟩ := six_large_sophie486_checks hs
  change (2 ^ (2 * s) + 1) / 5 = A * D at hX
  change m % 4 = 2 at hm4
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  rw [hmEq] at hX
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hpS hpG =>
    (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
  have hST : S ∪ G = T := by
    ext p
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hCardS : S.card ≤ 14 := by
    have hCard := Finset.card_union_of_disjoint hSG
    rw [hST, hG] at hCard
    omega
  have hSProd := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hDvd : (2 ^ m + 1) / 5 ∣ ∏ p ∈ T, p :=
    (dvd_mul_right _ _).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hCard : (G.filter (fun p => p ∣ A * D)).card = 3 := by
    rw [← hX]
    exact hB
  have hPower := three_binary_successor_eleven_power_le_486 hPrimeT hSG hST
    (fun p hp => (Finset.mem_filter.mp hp).2) hCardS hSProd hA hD (hX ▸ hDvd) hCard
  rw [← hX] at hPower
  exact hPower

private theorem binary_le_8050_of_power_bound {m v : ℕ} (hm4 : m % 4 = 2)
    (hWeight : (11 : ℕ) ^ v ≤ 11 ^ 485 * 2 ^ (m / 2 + 3))
    (hBudget : (2 : ℕ) ^ (m - 383) ≤ (2 ^ 14 * 10 ^ 503) * 11 ^ (80 + v)) :
    m ≤ 8050 := by
  by_contra! hm
  let s := m / 2
  have hSplit : m - 383 = s + (s - 383) := by dsimp only [s]; omega
  have hPower : (2 : ℕ) ^ (m - 383) ≤ 2 ^ s * (11 ^ 565 * 2 ^ 17 * 10 ^ 503) := calc
    _ ≤ (2 ^ 14 * 10 ^ 503) * 11 ^ (80 + v) := hBudget
    _ = (2 ^ 14 * 10 ^ 503) * (11 ^ 80 * 11 ^ v) := by rw [pow_add]
    _ ≤ (2 ^ 14 * 10 ^ 503) * (11 ^ 80 * (11 ^ 485 * 2 ^ (s + 3))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hWeight)
    _ = _ := by
      rw [pow_add (2 : ℕ) s 3,
        show (11 : ℕ) ^ 565 = 11 ^ 80 * 11 ^ 485 by exact pow_add (11 : ℕ) 80 485,
        show (2 : ℕ) ^ 17 = 2 ^ 14 * 2 ^ 3 by exact pow_add (2 : ℕ) 14 3]
      ac_rfl
  rw [hSplit, pow_add] at hPower
  have hReduced := Nat.le_of_mul_le_mul_left hPower (Nat.pow_pos (by decide))
  have hLower : (2 : ℕ) ^ 3643 ≤ 2 ^ (s - 383) :=
    Nat.pow_le_pow_right (by decide) (by dsimp only [s]; omega)
  exact (by decide +kernel : 11 ^ 565 * 2 ^ 17 * 10 ^ 503 < (2 : ℕ) ^ 3643).not_ge
    (hLower.trans hReduced)

/-- The reduced successor budget forces the binary exponent below 8051. -/
theorem core45_binary_le_8050_of_two_nonseed_budget_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 20 → G.card = 6 → B.card = 3 →
      (2 : ℕ) ^ (m - 383) ≤ (2 ^ 14 * 10 ^ 503) * 11 ^ (80 + ∑ p ∈ B, padicValNat 11 (p + 1)) →
      m ≤ 8050 := by
  intro P T G m B hCount hG hB hBudget
  exact binary_le_8050_of_power_bound hm4
    (core45_three_binary_successor_power_at_twenty h hS hm4 he4 hb hCore hCount hG hB) hBudget

private theorem binary_halves_at_most_4025 :
    sixLargeAtTwentyBinaryHalfIndices.filter
      (fun s => decide (s ≤ 4025 ∧ 2 * s ∉ binaryExponentsExcludedByDivisors2974 ∧
        2 * s ≠ 6502 ∧ 2 * s ≠ 8038)) = [2657, 2659, 3761] := by
  decide +kernel

/-- The binary catalog and the global seed divisors leave three exponents
below the reduced successor bound. -/
theorem core45_binary_cases_of_le_8050_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    T.card ≤ 20 → G.card = 6 → m ≤ 8050 → m = 5314 ∨ m = 5318 ∨ m = 7522 := by
  intro P T G m hCount hG hm
  change m % 4 = 2 at hm4
  have hmEq : 2 * (m / 2) = m := by omega
  have hs := (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).1
  have hAvoid := core45_binary_exponents_excluded_by_seed_divisors_2974 h hS hm4 he4 hb hCore
  have h6502 := core45_binary_exponent_ne_6502 h hS hm4 he4 hb hCore
  have h8038 := core45_binary_exponent_ne_8038 h hS hm4 he4 hb hCore
  have hFiltered : m / 2 ∈ sixLargeAtTwentyBinaryHalfIndices.filter
      (fun s => decide (s ≤ 4025 ∧ 2 * s ∉ binaryExponentsExcludedByDivisors2974 ∧
        2 * s ≠ 6502 ∧ 2 * s ≠ 8038)) :=
    List.mem_filter.mpr ⟨hs, decide_eq_true ⟨by omega, by simpa only [hmEq] using hAvoid,
      by simpa only [hmEq] using h6502, by simpa only [hmEq] using h8038⟩⟩
  rw [binary_halves_at_most_4025] at hFiltered
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFiltered
  omega

#print axioms core45_three_binary_successor_power_at_twenty
#print axioms core45_binary_le_8050_of_two_nonseed_budget_at_twenty
#print axioms core45_binary_cases_of_le_8050_at_twenty

end OMA.Erdos1052Z11SixLargeBinaryCap8050
