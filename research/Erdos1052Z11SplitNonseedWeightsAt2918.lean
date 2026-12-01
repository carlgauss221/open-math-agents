import Erdos1052Z11SplitNonseedWeightsAt2894
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SplitNonseedWeightsAt2918

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeSeedBlocksAt2894
  (binaryHalvesAt2894 binary_half_mem_at_2894_of_catalog)
open OMA.Erdos1052Z11BinaryHalf3041Obstruction (core45_binary_half_ne_3041)
open OMA.Erdos1052Z11BinarySmallWitnessesThrough1294 (core45_binary_half_not_mem_small_witnesses)
open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedIndicesBelow2764)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySurvivors9751)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexCases (core45_binary_half_index_mem_of_lt_19502)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve (binarySurvivors14203)
open OMA.Erdos1052Z11SixLargeCasesBelow2764 (core45_binary_ge_5314_at_six_large)
open OMA.Erdos1052Z11SixLargeRelativeElevenBound (core45_m_lt_relative_eleven_bound_at_six_large)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11SplitNonseedWeightsAt2894 (splitSupplierBinaryHalvesAt2894)
open private split_supplier_halves_coverage split_supplier_halves_bounds
  from Erdos1052Z11SplitNonseedWeightsAt2894

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 11000

private theorem eleven_terminal_residue_at_2918 :
    let Y := (1 + 11 ^ 2918 : ℕ) / 122
    0 < Y ∧ Y ≤ (2 ^ 5046 - 4) * 2 ^ 5042 ∧ Y % 2 ^ 5046 + 4 * 2 ^ 5042 < 2 ^ 5046 :=
  by decide +kernel

/-- A direct supplier from the eleven seed at exponent 2918 bounds the
binary valuation of the supplied successor. -/
theorem eleven_supplier_weight_le_5045_at_2918 {s q : ℕ}
    (hsBefore : s + 1 ≤ q) (hsDvd : s ∣ q + 1) (hqSeed : q ∣ (1 + 11 ^ 2918) / 122) :
    padicValNat 2 (s + 1) ≤ 5045 := by
  by_contra! hWeight
  have hPow : (2 : ℕ) ^ 5046 ∣ s + 1 :=
    (pow_dvd_pow 2 (by omega : 5046 ≤ padicValNat 2 (s + 1))).trans pow_padicValNat_dvd
  obtain ⟨hYPos, hYBound, hYResidue⟩ := eleven_terminal_residue_at_2918
  exact no_terminal_of_chain_of_residue (M := 2 ^ 5046) (B := 2 ^ 5042)
    (by decide +kernel) hPow hYPos hYBound hYResidue hqSeed
    (Or.inl ⟨Nat.lt_of_succ_le hsBefore, hsDvd⟩)

theorem binary_exponent_le_8612_of_split_suppliers_at_2918 {m r s q : ℕ}
    (hrWeight : padicValNat 2 (r + 1) ≤ m / 4 + 6)
    (hBudget : m ≤ 1408 + padicValNat 2 (r + 1) + padicValNat 2 (s + 1))
    (hsBefore : s + 1 ≤ q) (hsDvd : s ∣ q + 1) (hqSeed : q ∣ (1 + 11 ^ 2918) / 122) :
    m ≤ 8612 := by
  have hsWeight := eleven_supplier_weight_le_5045_at_2918 hsBefore hsDvd hqSeed
  omega

private theorem relative_window_has_no_new_binary_halves :
    ∀ s ∈ binarySurvivors9751, 2 * s < 16683 → 2 * s < 16557 :=
  by decide +kernel

/-- The relative window at exponent 2918 uses the same verified list of
binary half-indices as the window at exponent 2894. -/
theorem core45_binary_half_mem_at_2918 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2918) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 →
      padicValNat 2 n / 2 ∈ binaryHalvesAt2894 := by
  dsimp only
  intro hCount hG
  have hmLo := core45_binary_ge_5314_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hmHi := core45_m_lt_relative_eleven_bound_at_six_large h hS hm4 he4 hb hCore hCount hG
  rw [he] at hmHi
  change padicValNat 2 n < 16683 at hmHi
  have hCatalog := core45_binary_half_index_mem_of_lt_19502 h hS hm4 he4 hb hCore (by omega)
  have hExtended : padicValNat 2 n / 2 ∈ binarySurvivors14203 :=
    Finset.mem_union_left _ hCatalog
  have hMod := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have hPrior := relative_window_has_no_new_binary_halves _ hCatalog (by omega)
  exact binary_half_mem_at_2894_of_catalog hExtended (by omega) hPrior hMod

private theorem split_supplier_window_has_no_new_binary_halves :
    ∀ s ∈ binaryHalvesAt2894, s ≤ 4306 → s ≤ 4278 := by decide +kernel

/-- The direct-supplier bound and the existing small-divisor obstructions
leave the same five binary half-indices at exponent 2918. -/
theorem core45_binary_half_cases_at_2918_after_weight_cut {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2918) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 → padicValNat 2 n ≤ 8612 →
      padicValNat 2 n ≤ 8486 ∧ padicValNat 2 n / 2 ∈ splitSupplierBinaryHalvesAt2894 ∧
        (2, padicValNat 2 n / 2) ∈ seedIndicesBelow2764 := by
  dsimp only
  intro hCount hG hmHi
  have hCatalog := core45_binary_half_mem_at_2918 h hS hm4 he4 hb hCore he hCount hG
  have hSmall := core45_binary_half_not_mem_small_witnesses h hS hm4 he4 hb hCore
  have h3041 := core45_binary_half_ne_3041 h hS hm4 he4 hb hCore
  have hPrior := split_supplier_window_has_no_new_binary_halves _ hCatalog (by omega)
  have hCases := split_supplier_halves_coverage _ hCatalog hPrior hSmall h3041
  obtain ⟨hHalf, hIndex⟩ := split_supplier_halves_bounds _ hCases
  exact ⟨by omega, hCases, hIndex⟩

#print axioms eleven_supplier_weight_le_5045_at_2918
#print axioms binary_exponent_le_8612_of_split_suppliers_at_2918
#print axioms core45_binary_half_mem_at_2918
#print axioms core45_binary_half_cases_at_2918_after_weight_cut

end OMA.Erdos1052Z11SplitNonseedWeightsAt2918
