import Erdos1052Z11SeedIndexDataBelow3778
import Erdos1052Z11SplitNonseedWeightsBelow3242

namespace OMA.Erdos1052Z11SplitNonseedWeightsBelow3778

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedIndexDataBelow3778 (elevenHalvesBelow3778)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open OMA.Erdos1052Z11SplitNonseedWeightsBelow3242
  (splitSupplierBinaryHalvesBelow3242 core45_binary_half_cases_below_3242_after_weight_cut)
open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedIndicesBelow2764)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySurvivors9751)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexCases (core45_binary_half_index_mem_of_lt_19502)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 11000

private theorem direct_supplier_weight_lt_of_residues {Y A B s q : ℕ}
    (hMod : 5 ≤ (2 : ℕ) ^ A)
    (hResidue : 0 < Y ∧ Y ≤ (2 ^ A - 4) * B ∧ Y % 2 ^ A + 4 * B < 2 ^ A)
    (hsBefore : s + 1 ≤ q) (hsDvd : s ∣ q + 1) (hqSeed : q ∣ Y) :
    padicValNat 2 (s + 1) < A := by
  by_contra! hWeight
  have hPow : (2 : ℕ) ^ A ∣ s + 1 :=
    (pow_dvd_pow 2 hWeight).trans pow_padicValNat_dvd
  obtain ⟨hYPos, hYBound, hYResidue⟩ := hResidue
  exact no_terminal_of_chain_of_residue hMod hPow hYPos hYBound hYResidue hqSeed
    (Or.inl ⟨Nat.lt_of_succ_le hsBefore, hsDvd⟩)

private theorem eleven_terminal_residues_below_3778 :
    ∀ t ∈ elevenHalvesBelow3778,
      let Y := (1 + 11 ^ (2 * t) : ℕ) / 122
      0 < Y ∧ Y ≤ (2 ^ 6479 - 4) * 2 ^ 6474 ∧ Y % 2 ^ 6479 + 4 * 2 ^ 6474 < 2 ^ 6479 :=
  by decide +kernel

/-- A single terminal-residue bound applies to all ten eleven half-indices. -/
theorem eleven_supplier_weight_le_6478_below_3778 {t s q : ℕ}
    (ht : t ∈ elevenHalvesBelow3778)
    (hsBefore : s + 1 ≤ q) (hsDvd : s ∣ q + 1)
    (hqSeed : q ∣ (1 + 11 ^ (2 * t)) / 122) :
    padicValNat 2 (s + 1) ≤ 6478 := by
  have hWeight := direct_supplier_weight_lt_of_residues (A := 6479) (B := 2 ^ 6474)
    (by decide +kernel) (eleven_terminal_residues_below_3778 t ht) hsBefore hsDvd hqSeed
  omega

theorem binary_exponent_le_10522_of_split_suppliers_below_3778 {t m r s q : ℕ}
    (ht : t ∈ elevenHalvesBelow3778)
    (hrWeight : padicValNat 2 (r + 1) ≤ m / 4 + 6)
    (hBudget : m ≤ 1408 + padicValNat 2 (r + 1) + padicValNat 2 (s + 1))
    (hsBefore : s + 1 ≤ q) (hsDvd : s ∣ q + 1)
    (hqSeed : q ∣ (1 + 11 ^ (2 * t)) / 122) :
    m ≤ 10522 := by
  have hsWeight := eleven_supplier_weight_le_6478_below_3778 ht hsBefore hsDvd hqSeed
  omega

private theorem eleven_terminal_residues_below_3722 :
    ∀ t ∈ elevenHalvesBelow3778, t < 1861 →
      let Y := (1 + 11 ^ (2 * t) : ℕ) / 122
      0 < Y ∧ Y ≤ (2 ^ 6230 - 4) * 2 ^ 6224 ∧ Y % 2 ^ 6230 + 4 * 2 ^ 6224 < 2 ^ 6230 :=
  by decide +kernel

theorem eleven_supplier_weight_le_6229_below_3722 {t s q : ℕ}
    (ht : t ∈ elevenHalvesBelow3778) (htHi : t < 1861)
    (hsBefore : s + 1 ≤ q) (hsDvd : s ∣ q + 1)
    (hqSeed : q ∣ (1 + 11 ^ (2 * t)) / 122) :
    padicValNat 2 (s + 1) ≤ 6229 := by
  have hWeight := direct_supplier_weight_lt_of_residues (A := 6230) (B := 2 ^ 6224)
    (by decide +kernel) (eleven_terminal_residues_below_3722 t ht htHi) hsBefore hsDvd hqSeed
  omega

theorem binary_exponent_le_10190_of_split_suppliers_below_3722 {t m r s q : ℕ}
    (ht : t ∈ elevenHalvesBelow3778) (htHi : t < 1861)
    (hrWeight : padicValNat 2 (r + 1) ≤ m / 4 + 6)
    (hBudget : m ≤ 1408 + padicValNat 2 (r + 1) + padicValNat 2 (s + 1))
    (hsBefore : s + 1 ≤ q) (hsDvd : s ∣ q + 1)
    (hqSeed : q ∣ (1 + 11 ^ (2 * t)) / 122) :
    m ≤ 10190 := by
  have hsWeight := eleven_supplier_weight_le_6229_below_3722 ht htHi hsBefore hsDvd hqSeed
  omega

def splitSupplierBinaryHalvesBelow3778 : List ℕ :=
  splitSupplierBinaryHalvesBelow3242 ++ [5081, 5147, 5227]

private theorem new_split_supplier_halves_coverage :
    ∀ s ∈ binarySurvivors9751, 4662 < s → s ≤ 5261 → (s % 8 = 1 ∨ s % 8 = 3) →
      s ∈ ([5081, 5147, 5227] : List ℕ) := by decide +kernel

private theorem split_supplier_halves_bounds :
    ∀ s ∈ splitSupplierBinaryHalvesBelow3778, s ≤ 5227 ∧ (2, s) ∈ seedIndicesBelow2764 :=
  by decide +kernel

/-- The ten remaining binary indices all have existing shape certificates. -/
theorem core45_binary_half_cases_below_3778_after_weight_cut {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 → padicValNat 2 n ≤ 10522 →
      padicValNat 2 n ≤ 10454 ∧ padicValNat 2 n / 2 ∈ splitSupplierBinaryHalvesBelow3778 ∧
        (2, padicValNat 2 n / 2) ∈ seedIndicesBelow2764 := by
  dsimp only
  intro hCount hG hmHi
  have hCases : padicValNat 2 n / 2 ∈ splitSupplierBinaryHalvesBelow3778 := by
    by_cases hPrior : padicValNat 2 n ≤ 9324
    · obtain ⟨_, hIndex, _⟩ :=
        core45_binary_half_cases_below_3242_after_weight_cut h hS hm4 he4 hb hCore hCount hG hPrior
      exact List.mem_append_left _ hIndex
    · have hCatalog := core45_binary_half_index_mem_of_lt_19502 h hS hm4 he4 hb hCore (by omega)
      have hMod := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
      exact List.mem_append_right _ (new_split_supplier_halves_coverage _ hCatalog (by omega) (by omega) hMod)
  obtain ⟨hUpper, hIndex⟩ := split_supplier_halves_bounds _ hCases
  exact ⟨by omega, hCases, hIndex⟩

#print axioms eleven_supplier_weight_le_6478_below_3778
#print axioms binary_exponent_le_10522_of_split_suppliers_below_3778
#print axioms eleven_supplier_weight_le_6229_below_3722
#print axioms binary_exponent_le_10190_of_split_suppliers_below_3722
#print axioms core45_binary_half_cases_below_3778_after_weight_cut

end OMA.Erdos1052Z11SplitNonseedWeightsBelow3778
