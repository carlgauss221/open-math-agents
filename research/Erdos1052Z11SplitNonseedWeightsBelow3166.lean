import Erdos1052Z11SeedIndexDataBelow3166
import Erdos1052Z11SplitNonseedWeightsAt2894

namespace OMA.Erdos1052Z11SplitNonseedWeightsBelow3166

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedIndexDataBelow3166 (elevenHalvesBelow3166)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open OMA.Erdos1052Z11SplitNonseedWeightsAt2894 (splitSupplierBinaryHalvesAt2894)
open OMA.Erdos1052Z11BinaryHalf3041Obstruction (core45_binary_half_ne_3041)
open OMA.Erdos1052Z11BinarySmallWitnessesThrough1294
  (binarySmallWitnessHalves core45_binary_half_not_mem_small_witnesses)
open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedIndicesBelow2764)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySurvivors9751)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexCases (core45_binary_half_index_mem_of_lt_19502)
open OMA.Erdos1052Z11SixLargeCasesBelow2764 (core45_binary_ge_5314_at_six_large)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 11000

private theorem eleven_terminal_residues_below_3166 :
    ∀ t ∈ elevenHalvesBelow3166,
      let Y := (1 + 11 ^ (2 * t) : ℕ) / 122
      0 < Y ∧ Y ≤ (2 ^ 5392 - 4) * 2 ^ 5388 ∧ Y % 2 ^ 5392 + 4 * 2 ^ 5388 < 2 ^ 5392 :=
  by decide +kernel

/-- The five eleven seeds give one common valuation bound for a prime with
a direct supplier among their divisors. -/
theorem eleven_supplier_weight_le_5391_below_3166 {t s q : ℕ}
    (ht : t ∈ elevenHalvesBelow3166)
    (hsBefore : s + 1 ≤ q) (hsDvd : s ∣ q + 1)
    (hqSeed : q ∣ (1 + 11 ^ (2 * t)) / 122) :
    padicValNat 2 (s + 1) ≤ 5391 := by
  by_contra! hWeight
  have hPow : (2 : ℕ) ^ 5392 ∣ s + 1 :=
    (pow_dvd_pow 2 (by omega : 5392 ≤ padicValNat 2 (s + 1))).trans pow_padicValNat_dvd
  obtain ⟨hYPos, hYBound, hYResidue⟩ := eleven_terminal_residues_below_3166 t ht
  exact no_terminal_of_chain_of_residue (M := 2 ^ 5392) (B := 2 ^ 5388)
    (by decide +kernel) hPow hYPos hYBound hYResidue hqSeed
    (Or.inl ⟨Nat.lt_of_succ_le hsBefore, hsDvd⟩)

theorem binary_exponent_le_9073_of_split_suppliers_below_3166 {t m r s q : ℕ}
    (ht : t ∈ elevenHalvesBelow3166)
    (hrWeight : padicValNat 2 (r + 1) ≤ m / 4 + 6)
    (hBudget : m ≤ 1408 + padicValNat 2 (r + 1) + padicValNat 2 (s + 1))
    (hsBefore : s + 1 ≤ q) (hsDvd : s ∣ q + 1)
    (hqSeed : q ∣ (1 + 11 ^ (2 * t)) / 122) :
    m ≤ 9073 := by
  have hsWeight := eleven_supplier_weight_le_5391_below_3166 ht hsBefore hsDvd hqSeed
  omega

def splitSupplierBinaryHalvesBelow3166 : List ℕ := splitSupplierBinaryHalvesAt2894 ++ [4339]

private theorem split_supplier_halves_coverage :
    ∀ s ∈ binarySurvivors9751, 2657 ≤ s → s ≤ 4536 → (s % 8 = 1 ∨ s % 8 = 3) →
      s ∉ binarySmallWitnessHalves → s ≠ 3041 → s ∈ splitSupplierBinaryHalvesBelow3166 :=
  by decide +kernel

private theorem split_supplier_halves_bounds :
    ∀ s ∈ splitSupplierBinaryHalvesBelow3166, s ≤ 4339 ∧ (2, s) ∈ seedIndicesBelow2764 :=
  by decide +kernel

/-- A binary exponent under the common supplier bound uses six already
certified successor-shape indices. -/
theorem core45_binary_half_cases_below_3166_after_weight_cut {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 → padicValNat 2 n ≤ 9073 →
      padicValNat 2 n ≤ 8678 ∧ padicValNat 2 n / 2 ∈ splitSupplierBinaryHalvesBelow3166 ∧
        (2, padicValNat 2 n / 2) ∈ seedIndicesBelow2764 := by
  dsimp only
  intro hCount hG hmHi
  have hmLo := core45_binary_ge_5314_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hCatalog := core45_binary_half_index_mem_of_lt_19502 h hS hm4 he4 hb hCore (by omega)
  have hMod := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have hSmall := core45_binary_half_not_mem_small_witnesses h hS hm4 he4 hb hCore
  have h3041 := core45_binary_half_ne_3041 h hS hm4 he4 hb hCore
  have hCases := split_supplier_halves_coverage _ hCatalog (by omega) (by omega) hMod hSmall h3041
  obtain ⟨hUpper, hIndex⟩ := split_supplier_halves_bounds _ hCases
  exact ⟨by omega, hCases, hIndex⟩

#print axioms eleven_supplier_weight_le_5391_below_3166
#print axioms binary_exponent_le_9073_of_split_suppliers_below_3166
#print axioms core45_binary_half_cases_below_3166_after_weight_cut

end OMA.Erdos1052Z11SplitNonseedWeightsBelow3166
