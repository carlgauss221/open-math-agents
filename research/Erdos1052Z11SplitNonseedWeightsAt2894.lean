import Erdos1052Z11BinaryCasesAt2894
import Erdos1052Z11BinaryHalf3041Obstruction
import Erdos1052Z11BinarySmallWitnessesThrough1294
import Erdos1052Z11SeedProductOrderBelow2764
import Erdos1052Z11ShortElevenChainResidue

namespace OMA.Erdos1052Z11SplitNonseedWeightsAt2894

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeSeedBlocksAt2894
  (binaryHalvesAt2894 core45_binary_half_mem_at_2894)
open OMA.Erdos1052Z11BinaryHalf3041Obstruction (core45_binary_half_ne_3041)
open OMA.Erdos1052Z11BinarySmallWitnessesThrough1294
  (binarySmallWitnessHalves core45_binary_half_not_mem_small_witnesses)
open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedIndicesBelow2764)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 11000

private theorem eleven_terminal_residue_at_2894 :
    let Y := (1 + 11 ^ 2894 : ℕ) / 122
    0 < Y ∧ Y ≤ (2 ^ 5004 - 4) * 2 ^ 5001 ∧ Y % 2 ^ 5004 + 4 * 2 ^ 5001 < 2 ^ 5004 :=
  by decide +kernel

/-- An exterior prime with a direct supplier in the eleven seed at exponent
2894 has binary successor valuation at most 5003. -/
theorem eleven_supplier_weight_le_5003_at_2894 {s q : ℕ}
    (hsBefore : s + 1 ≤ q) (hsDvd : s ∣ q + 1) (hqSeed : q ∣ (1 + 11 ^ 2894) / 122) :
    padicValNat 2 (s + 1) ≤ 5003 := by
  by_contra! hWeight
  have hPow : (2 : ℕ) ^ 5004 ∣ s + 1 :=
    (pow_dvd_pow 2 (by omega : 5004 ≤ padicValNat 2 (s + 1))).trans pow_padicValNat_dvd
  obtain ⟨hYPos, hYBound, hYResidue⟩ := eleven_terminal_residue_at_2894
  exact no_terminal_of_chain_of_residue (M := 2 ^ 5004) (B := 2 ^ 5001)
    (by decide +kernel) hPow hYPos hYBound hYResidue hqSeed
    (Or.inl ⟨Nat.lt_of_succ_le hsBefore, hsDvd⟩)

/-- The two direct suppliers and the remaining valuation budget bound the
binary exponent at the eleven exponent 2894. -/
theorem binary_exponent_le_8556_of_split_suppliers_at_2894 {m r s q : ℕ}
    (hrWeight : padicValNat 2 (r + 1) ≤ m / 4 + 6)
    (hBudget : m ≤ 1408 + padicValNat 2 (r + 1) + padicValNat 2 (s + 1))
    (hsBefore : s + 1 ≤ q) (hsDvd : s ∣ q + 1) (hqSeed : q ∣ (1 + 11 ^ 2894) / 122) :
    m ≤ 8556 := by
  have hsWeight := eleven_supplier_weight_le_5003_at_2894 hsBefore hsDvd hqSeed
  omega

/-- Half-indices left after the split-supplier weight bound and the published
small-divisor obstructions. -/
def splitSupplierBinaryHalvesAt2894 : List ℕ := [2657, 2659, 3761, 4153, 4243]

private theorem split_supplier_halves_coverage :
    ∀ t ∈ binaryHalvesAt2894, t ≤ 4278 → t ∉ binarySmallWitnessHalves → t ≠ 3041 →
      t ∈ splitSupplierBinaryHalvesAt2894 := by decide +kernel

private theorem split_supplier_halves_bounds :
    ∀ t ∈ splitSupplierBinaryHalvesAt2894, t ≤ 4243 ∧ (2, t) ∈ seedIndicesBelow2764 :=
  by decide +kernel

/-- At exponent 2894 the split-supplier weight cut leaves five binary
half-indices, all covered by the earlier successor-shape certificates. -/
theorem core45_binary_half_cases_at_2894_after_weight_cut {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2894) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 → padicValNat 2 n ≤ 8556 →
      padicValNat 2 n ≤ 8486 ∧ padicValNat 2 n / 2 ∈ splitSupplierBinaryHalvesAt2894 ∧
        (2, padicValNat 2 n / 2) ∈ seedIndicesBelow2764 := by
  dsimp only
  intro hCount hG hmHi
  have hCatalog := core45_binary_half_mem_at_2894 h hS hm4 he4 hb hCore he hCount hG
  have hSmall := core45_binary_half_not_mem_small_witnesses h hS hm4 he4 hb hCore
  have h3041 := core45_binary_half_ne_3041 h hS hm4 he4 hb hCore
  have hCases := split_supplier_halves_coverage _ hCatalog (by omega) hSmall h3041
  obtain ⟨hHalf, hIndex⟩ := split_supplier_halves_bounds _ hCases
  exact ⟨by omega, hCases, hIndex⟩

#print axioms eleven_supplier_weight_le_5003_at_2894
#print axioms binary_exponent_le_8556_of_split_suppliers_at_2894
#print axioms core45_binary_half_cases_at_2894_after_weight_cut

end OMA.Erdos1052Z11SplitNonseedWeightsAt2894
