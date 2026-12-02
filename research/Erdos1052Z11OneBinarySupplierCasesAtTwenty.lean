import Erdos1052Z11SingleBinarySupplierClustersAtTwenty
import Erdos1052Z11OneBinaryClusterPower
import Erdos1052Z11OneBinarySupplierBudgetAtTwenty
import Erdos1052Z11SixLargeBinaryCap8050

namespace OMA.Erdos1052Z11OneBinarySupplierCasesAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11UpperBinarySophieData (upperBinarySophieA upperBinarySophieB)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SixLargeSophie486 (six_large_sophie486_checks)
open OMA.Erdos1052Z11SixLargeBinaryCap8050 (core45_binary_cases_of_le_8050_at_twenty)
open OMA.Erdos1052Z11SingleBinarySupplierClustersAtTwenty (core45_single_binary_supplier_clusters_at_twenty)
open OMA.Erdos1052Z11OneBinaryClusterPower (one_binary_cluster_power_le_486)
open OMA.Erdos1052Z11OneBinarySupplierBudgetAtTwenty
  (core45_three_nonseed_power_le_with_one_binary_supplier)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 10000

private theorem binary_le_8050_of_single_supplier {m Q : ℕ}
    (hm4 : m % 4 = 2)
    (hQ : Q ≤ 11 ^ 485 * 2 ^ (m / 2 + 4))
    (hBudget : (2 : ℕ) ^ (m - 382) ≤ (2 ^ 14 * 10 ^ 503) * 11 ^ 80 * Q) :
    m ≤ 8050 := by
  by_contra! hm
  let s := m / 2
  have hSplit : m - 382 = s + (s - 382) := by dsimp only [s]; omega
  have hFactor : ∀ k : ℕ,
      (2 ^ 14 * 10 ^ 503) * 11 ^ 80 * (11 ^ 485 * 2 ^ (k + 4)) =
        2 ^ k * (11 ^ 565 * 2 ^ 18 * 10 ^ 503) := by
    intro k
    rw [pow_add (2 : ℕ) k 4, show (11 : ℕ) ^ 565 = 11 ^ 80 * 11 ^ 485 by exact pow_add (11 : ℕ) 80 485,
      show (2 : ℕ) ^ 18 = 2 ^ 14 * 2 ^ 4 by exact pow_add (2 : ℕ) 14 4]
    ac_rfl
  have hBound := hBudget.trans (Nat.mul_le_mul_left ((2 ^ 14 * 10 ^ 503) * 11 ^ 80) hQ)
  change (2 : ℕ) ^ (m - 382) ≤ (2 ^ 14 * 10 ^ 503) * 11 ^ 80 * (11 ^ 485 * 2 ^ (s + 4)) at hBound
  rw [hSplit, pow_add, hFactor] at hBound
  have hReduced := Nat.le_of_mul_le_mul_left hBound (Nat.pow_pos (by decide))
  have hLower : (2 : ℕ) ^ 3645 ≤ 2 ^ (s - 382) :=
    Nat.pow_le_pow_right (by decide) (by dsimp only [s]; omega)
  exact (by decide +kernel : 11 ^ 565 * 2 ^ 18 * 10 ^ 503 < (2 : ℕ) ^ 3645).not_ge
    (hLower.trans hReduced)

/-- A binary factor with no large nonseed recipient restricts the binary
exponent to three possibilities in the three-nonseed profile. -/
theorem core45_one_binary_supplier_cases_at_twenty {n b q : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 3 → q ∈ B → (∀ r ∈ N, ¬ r ∣ q + 1) →
      m ≤ 8050 ∧ (m = 5314 ∨ m = 5318 ∨ m = 7522) := by
  intro P T G m e B N hCount hG hN hqB hFree
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let s := m / 2
  let A := upperBinarySophieA s
  let D := upperBinarySophieB s
  obtain ⟨p, y, C, K, hpq, hPair, hESet, hDis, hUnion, hC, hK, hCS, hKS⟩ :=
    core45_single_binary_supplier_clusters_at_twenty h hS hm4 he4 hb hCore hCount hG hN hqB hFree
  obtain ⟨hBudget, hJoint⟩ := core45_three_nonseed_power_le_with_one_binary_supplier
    (p := p) (q := q) (y := y) (C := C) (K := K) h hS hm4 he4 hb hCore
    hCount hG hN hpq hPair hESet hDis hUnion hC hK hCS hKS
  have hST : S ∪ G = T := by
    ext r
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hPrime (r : ℕ) (hr : r ∈ T) : r.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hr).1))
  have hSProd := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  obtain ⟨hX, hA, hD⟩ := six_large_sophie486_checks
    (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).1
  change (2 ^ (2 * s) + 1) / 5 = A * D at hX
  change m % 4 = 2 at hm4
  rw [show 2 * s = m by dsimp only [s]; omega] at hX
  have hDvd : A * D ∣ ∏ r ∈ T, r := hX ▸ (dvd_mul_right _ _).trans
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hBPair : G.filter (fun r => r ∣ A * D) = {p, q} := by
    rw [← hX]
    exact hPair
  have hQ := one_binary_cluster_power_le_486 hPrime hST hSProd hA hD hDvd hpq hBPair hJoint
  rw [← hX] at hQ
  let Wc := ∑ r ∈ C, padicValNat 2 (r + 1)
  let Vc := ∑ r ∈ C, padicValNat 11 (r + 1)
  let Vb := ∑ r ∈ B, padicValNat 11 (r + 1)
  change (2 : ℕ) ^ Wc * 11 ^ (Vc + Vb) ≤ 11 ^ 485 * 2 ^ (s + 4) at hQ
  rw [Nat.add_comm Vc Vb] at hQ
  have hm := binary_le_8050_of_single_supplier hm4 hQ hBudget
  exact ⟨hm, core45_binary_cases_of_le_8050_at_twenty h hS hm4 he4 hb hCore hCount hG hm⟩

#print axioms core45_one_binary_supplier_cases_at_twenty

end OMA.Erdos1052Z11OneBinarySupplierCasesAtTwenty
