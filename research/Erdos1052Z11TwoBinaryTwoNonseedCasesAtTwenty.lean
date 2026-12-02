import Erdos1052Z11SixLargeBinaryCap8050
import Erdos1052Z11TwoBinarySupplierPower486
import Erdos1052Z11TwoNonseedMixedSupplierBudget

namespace OMA.Erdos1052Z11TwoBinaryTwoNonseedCasesAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11UpperBinarySophieData (upperBinarySophieA upperBinarySophieB)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SixLargeSophie486 (six_large_sophie486_checks)
open OMA.Erdos1052Z11SixLargeBinaryCap8050 (core45_binary_cases_of_le_8050_at_twenty)
open OMA.Erdos1052Z11TwoBinarySupplierPower486 (two_binary_supplier_power_le_486)
open OMA.Erdos1052Z11TwoNonseedMixedSupplierBudget
  (core45_two_nonseed_power_le_of_mixed_suppliers)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 3700

private theorem binary_le_8050_of_mixed_supplier_power {m Q : ℕ} (hm4 : m % 4 = 2)
    (hSupplier : Q ≤ 11 ^ 485 * 2 ^ (m / 2 + 3))
    (hBudget : (2 : ℕ) ^ (m - 383) ≤ (2 ^ 14 * 10 ^ 503) * (11 ^ 80 * Q)) :
    m ≤ 8050 := by
  by_contra! hm
  let s := m / 2
  have hmSplit : m - 383 = s + (s - 383) := by dsimp only [s]; omega
  have hPower : (2 : ℕ) ^ (m - 383) ≤ 2 ^ s * (11 ^ 565 * 2 ^ 17 * 10 ^ 503) := calc
    _ ≤ (2 ^ 14 * 10 ^ 503) * (11 ^ 80 * Q) := hBudget
    _ ≤ (2 ^ 14 * 10 ^ 503) * (11 ^ 80 * (11 ^ 485 * 2 ^ (s + 3))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSupplier)
    _ = _ := by
      rw [pow_add (2 : ℕ) s 3,
        show (11 : ℕ) ^ 565 = 11 ^ 80 * 11 ^ 485 by exact pow_add (11 : ℕ) 80 485,
        show (2 : ℕ) ^ 17 = 2 ^ 14 * 2 ^ 3 by exact pow_add (2 : ℕ) 14 3]
      ac_rfl
  rw [hmSplit, pow_add] at hPower
  have hReduced := Nat.le_of_mul_le_mul_left hPower (Nat.pow_pos (by decide))
  have hLower : (2 : ℕ) ^ 3643 ≤ 2 ^ (s - 383) :=
    Nat.pow_le_pow_right (by decide) (by dsimp only [s]; omega)
  exact (by decide +kernel : 11 ^ 565 * 2 ^ 17 * 10 ^ 503 < (2 : ℕ) ^ 3643).not_ge
    (hLower.trans hReduced)

/-- Two large binary factors and two large nonseeds, with six large exteriors
in total, restrict the binary exponent to three values in either core. -/
theorem core45_two_binary_two_nonseed_cases_at_twenty {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → N.card = 2 →
      m ≤ 8050 ∧ (m = 5314 ∨ m = 5318 ∨ m = 7522) := by
  intro P T G m e B N hCount hG hB hN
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
  have hST : S ∪ G = T := by
    ext p
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hSProd := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hDvd : (2 ^ m + 1) / 5 ∣ ∏ p ∈ T, p :=
    (dvd_mul_right _ _).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  obtain ⟨p, p', q, hpp', hBSet, hq, hq11, hLink, hBudget⟩ :=
    core45_two_nonseed_power_le_of_mixed_suppliers h hS hm4 he4 hb hCore hCount hG hB hN
  have hPair : G.filter (fun x => x ∣ A * D) = {p, p'} := by
    rw [← hX]
    exact hBSet
  have hSupplier := two_binary_supplier_power_le_486 hPrimeT hST hSProd hA hD
    (hX ▸ hDvd) hpp' hPair hq hq11 hLink
  rw [← hX] at hSupplier
  have hm := binary_le_8050_of_mixed_supplier_power hm4 hSupplier hBudget
  exact ⟨hm, core45_binary_cases_of_le_8050_at_twenty h hS hm4 he4 hb hCore hCount hG hm⟩

#print axioms core45_two_binary_two_nonseed_cases_at_twenty

end OMA.Erdos1052Z11TwoBinaryTwoNonseedCasesAtTwenty
