import Erdos1052Z11ElevenHalfIndexCoverageBelow3778
import Erdos1052Z11SeedIndexCatalogBelow3242
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeedIndexDataBelow3778

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedIndexDataBelow3242 (binaryHalvesBelow3242)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySurvivors9751)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
  (additionalBinarySurvivors14203 core45_binary_half_index_mem_at_six_large)
open OMA.Erdos1052Z11SixLargeCasesBelow2764 (core45_binary_ge_5314_at_six_large)
open OMA.Erdos1052Z11SixLargeRelativeElevenBound (core45_m_lt_relative_eleven_bound_at_six_large)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open private binary_halves_coverage from Erdos1052Z11SeedIndexCatalogBelow3166
open private additional_binary_halves_coverage from Erdos1052Z11SeedIndexCatalogBelow3242

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

private theorem new_lower_halves_coverage :
    ∀ s ∈ binarySurvivors9751, 18300 ≤ 2 * s → 2 * s < 21030 →
      (s % 8 = 1 ∨ s % 8 = 3) → s ∈ additionalBinaryHalvesBelow3778 := by decide +kernel

private theorem new_upper_halves_coverage :
    ∀ s ∈ additionalBinarySurvivors14203, 2 * s < 21030 →
      (s % 8 = 1 ∨ s % 8 = 3) → s ∈ additionalBinaryHalvesBelow3778 := by decide +kernel

private theorem previous_halves_coverage {s : ℕ} (hs : s ∈ binarySurvivors9751)
    (hLo : 5314 ≤ 2 * s) (hHi : 2 * s < 18300) (hMod : s % 8 = 1 ∨ s % 8 = 3) :
    s ∈ binaryHalvesBelow3242 := by
  by_cases hPrior : 2 * s < 17733
  · exact List.mem_append_left _ (binary_halves_coverage s hs hLo hPrior hMod)
  · exact List.mem_append_right _ (additional_binary_halves_coverage s hs (by omega) hHi hMod)

/-- The new relative bound uses both parts of the existing binary divisor sieve. -/
theorem core45_binary_half_mem_below_3778 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hIndex : n.factorization 11 / 2 ∈ elevenHalvesBelow3778) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 →
      padicValNat 2 n / 2 ∈ binaryHalvesBelow3778 := by
  dsimp only
  intro hCount hG
  let s := padicValNat 2 n / 2
  change s ∈ binaryHalvesBelow3778
  have htHi := (by decide +kernel : ∀ t ∈ elevenHalvesBelow3778, t ≤ 1873) _ hIndex
  have heHi : n.factorization 11 ≤ 3746 := by omega
  have hmRel := core45_m_lt_relative_eleven_bound_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hmLo := core45_binary_ge_5314_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hLo : 5314 ≤ 2 * s := by dsimp only [s]; omega
  have hHi : 2 * s < 21030 := by dsimp only [s]; omega
  have hCatalog := core45_binary_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hMod := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  rcases Finset.mem_union.mp hCatalog with hLower | hUpper
  · by_cases hPrior : 2 * s < 18300
    · exact List.mem_append_left _ (previous_halves_coverage hLower hLo hPrior hMod)
    · exact List.mem_append_right _ (new_lower_halves_coverage s hLower (by omega) hHi hMod)
  · exact List.mem_append_right _
      (new_upper_halves_coverage s (List.mem_toFinset.mp hUpper) hHi hMod)

#print axioms core45_binary_half_mem_below_3778

end OMA.Erdos1052Z11SeedIndexDataBelow3778
