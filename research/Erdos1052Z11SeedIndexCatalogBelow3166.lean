import Erdos1052Z11ElevenHalfIndexCoverageBelow3166
import Erdos1052Z11BinaryCasesAt2894

namespace OMA.Erdos1052Z11SeedIndexDataBelow3166

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySurvivors9751)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexCases (core45_binary_half_index_mem_of_lt_19502)
open OMA.Erdos1052Z11SixLargeCasesBelow2764 (core45_binary_ge_5314_at_six_large)
open OMA.Erdos1052Z11SixLargeRelativeElevenBound (core45_m_lt_relative_eleven_bound_at_six_large)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

private theorem binary_halves_coverage :
    ∀ s ∈ binarySurvivors9751, 5314 ≤ 2 * s → 2 * s < 17733 →
      (s % 8 = 1 ∨ s % 8 = 3) → s ∈ binaryHalvesBelow3166 := by decide +kernel

/-- The relative bound at any of the five eleven indices leaves the same
46 binary indices as before and three further ones. -/
theorem core45_binary_half_mem_below_3166 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hIndex : n.factorization 11 / 2 ∈ elevenHalvesBelow3166) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 →
      padicValNat 2 n / 2 ∈ binaryHalvesBelow3166 := by
  dsimp only
  intro hCount hG
  have htHi := (by decide +kernel : ∀ t ∈ elevenHalvesBelow3166, t ≤ 1559) _ hIndex
  have heHi : n.factorization 11 ≤ 3118 := by omega
  have hmRel := core45_m_lt_relative_eleven_bound_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hmHi : padicValNat 2 n < 17733 := by omega
  have hmLo := core45_binary_ge_5314_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hCatalog := core45_binary_half_index_mem_of_lt_19502 h hS hm4 he4 hb hCore (by omega)
  have hMod := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  exact binary_halves_coverage _ hCatalog (by omega) (by omega) hMod

#print axioms core45_binary_half_mem_below_3166

end OMA.Erdos1052Z11SeedIndexDataBelow3166
