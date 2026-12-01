import Erdos1052Z11FullBinarySophieBlocksData
import Erdos1052Z11SeedIndexCatalogBelow3778
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FullBinarySophieBlocks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedIndexDataBelow3778 (binaryHalvesBelow3778)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySurvivors9751)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
  (additionalBinarySurvivors14203 core45_binary_half_index_mem_at_six_large)
open OMA.Erdos1052Z11SixLargeCasesBelow2764 (core45_binary_ge_5314_at_six_large)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open private previous_halves_coverage new_lower_halves_coverage new_upper_halves_coverage
  from Erdos1052Z11SeedIndexCatalogBelow3778

set_option maxRecDepth 26000
set_option maxHeartbeats 14000000

def fullBinaryHalvesAtMostSixLarge : List ℕ :=
  binaryHalvesBelow3778 ++ newBinaryHalvesAtMostSixLarge

theorem full_binary_half_catalogue_length : fullBinaryHalvesAtMostSixLarge.length = 106 := by
  decide +kernel

private theorem lower_halves_coverage {s : ℕ} (hs : s ∈ binarySurvivors9751)
    (hLo : 5314 ≤ 2 * s) (hMod : s % 8 = 1 ∨ s % 8 = 3) : s ∈ binaryHalvesBelow3778 := by
  have hHi := (by decide +kernel : ∀ t ∈ binarySurvivors9751, 2 * t < 21030) s hs
  by_cases hPrior : 2 * s < 18300
  · exact List.mem_append_left _ (previous_halves_coverage hs hLo hPrior hMod)
  · exact List.mem_append_right _ (new_lower_halves_coverage s hs (by omega) hHi hMod)

private theorem remaining_upper_halves_coverage :
    ∀ s ∈ additionalBinarySurvivors14203, 21030 ≤ 2 * s → (s % 8 = 1 ∨ s % 8 = 3) →
      s ∈ newBinaryHalvesAtMostSixLarge := by decide +kernel

/-- Membership in the binary divisor sieve, the lower valuation bound, and
the mod-eight restriction together give the 106-element half-index list. -/
theorem core45_binary_half_mem_full_sophie_catalogue {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 →
      padicValNat 2 n / 2 ∈ fullBinaryHalvesAtMostSixLarge := by
  dsimp only
  intro hCount hG
  let s := padicValNat 2 n / 2
  change s ∈ fullBinaryHalvesAtMostSixLarge
  have hmLo := core45_binary_ge_5314_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hLo : 5314 ≤ 2 * s := by dsimp only [s]; omega
  have hCatalog := core45_binary_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hMod := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  rcases Finset.mem_union.mp hCatalog with hLower | hUpper
  · exact List.mem_append_left _ (lower_halves_coverage hLower hLo hMod)
  · have hMem : s ∈ additionalBinarySurvivors14203 := List.mem_toFinset.mp hUpper
    by_cases hPrior : 2 * s < 21030
    · exact List.mem_append_left _ (List.mem_append_right _
        (new_upper_halves_coverage s hMem hPrior hMod))
    · exact List.mem_append_right _ (remaining_upper_halves_coverage s hMem (by omega) hMod)

#print axioms full_binary_half_catalogue_length
#print axioms core45_binary_half_mem_full_sophie_catalogue

end OMA.Erdos1052Z11FullBinarySophieBlocks
