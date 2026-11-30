import Erdos1052Z11NearExactTwelveSeedPrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveBinaryPrefixCover

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTwelveSeedPrimesSupport (EighthSuccessorSupport seedPrefixOfEight)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth
  (beforeEighthList beforeEighthTable mem_before_eighth_table)
open OMA.Erdos1052Z11NearExactTwelveEighthSeedSupport
  (eighth_seed_candidate_of_shape eighth_seed_candidates_eq_toFinset)
open OMA.Erdos1052Z11NearExactTwelveSeedCatalogChecks
  (before_eighth_avoids_seed_windows eighth_avoids_seed_windows)
open OMA.Erdos1052Z11NearExactTwelveSeedWindowProducts
  (windowProductsAvoid no_binary_seed_of_products_avoid)
open OMA.Erdos1052Z11NearExactTwelveSeedCore (binary_seed_mem_core_factors)
open OMA.Erdos1052Z11NearExactTwelveSeedSmall (binaryCoreFactors)
open private eighth_shape_mono prefix_seed_divisor_mem_core from Erdos1052Z11NearExactTwelveSeedPrimes
open private seed_divisor_mod_four from Erdos1052Z11NearExactTenSeedLarge

set_option maxRecDepth 16000

/-- Every binary seed factor in the eight-prime prefix is among the three
covered core factors once the exponent is in the checked window. -/
theorem binary_seed_cover_of_eight {m b c v w : ℕ} {U : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hm4 : m % 4 = 2) (hmLo : 422 ≤ m) (hmHi : m < 1318)
    (hPrior : insert v U ⊆ beforeEighthTable b c)
    (hwLo : 41000000000000000000 < w) (hwHi : w < 201 * 10 ^ 29)
    (hShape : EighthSuccessorSupport b c w (insert v U))
    (hPrimes : ∀ d ∈ seedPrefixOfEight b c v w U, d.Prime ∧ d ≠ 2) :
    ∀ d ∈ seedPrefixOfEight b c v w U, d ∣ 2 ^ m + 1 → d ∈ binaryCoreFactors := by
  have hAvoid (d : ℕ) (hd : d ∈ insert w (insert v U)) (hd4 : d % 4 = 1) :
      windowProductsAvoid d = true := by
    rcases Finset.mem_insert.mp hd with rfl | hEarlier
    · have hW := eighth_seed_candidate_of_shape hb hc hwLo hwHi hd4 (eighth_shape_mono hPrior hShape)
      have hTable : beforeEighthTable b c = (beforeEighthList b c).toFinset := by
        ext f
        rw [mem_before_eighth_table, List.mem_toFinset]
      rw [hTable, eighth_seed_candidates_eq_toFinset] at hW
      exact eighth_avoids_seed_windows hb hc (List.mem_toFinset.mp hW)
    · exact before_eighth_avoids_seed_windows hb hc (hPrior hEarlier)
  intro d hd hDiv
  have hd4 := seed_divisor_mod_four (m := m) (e := 0) (hPrimes d hd).1 (hPrimes d hd).2
    (by omega) (by decide) (.inl hDiv)
  have hdCore := prefix_seed_divisor_mem_core hd hDiv hAvoid hd4
    (no_binary_seed_of_products_avoid hm4 hmLo hmHi)
  exact binary_seed_mem_core_factors hb hc hm4 hmLo hmHi hdCore hDiv

end OMA.Erdos1052Z11NearExactTwelveBinaryPrefixCover

#print axioms OMA.Erdos1052Z11NearExactTwelveBinaryPrefixCover.binary_seed_cover_of_eight
