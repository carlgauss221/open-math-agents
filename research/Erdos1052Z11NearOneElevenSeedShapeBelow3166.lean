import Erdos1052Z11NearOneElevenSeedShapeBelow3166Part1
import Erdos1052Z11NearOneElevenSeedShapeBelow3166Part2
import Erdos1052Z11NearOneElevenSeedShapeBelow3166Part3
import Erdos1052Z11NearOneElevenSeedShapeBelow3166Part4

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3166

open OMA.Erdos1052Z11SeedIndexDataBelow3166 (elevenHalvesBelow3166)

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearSmallBinaryOneExteriorChecks (two_free_multiplier_mem)
open OMA.Erdos1052Z11NearOneSeedShapeThrough1726 (near_one_seed_product_mem)
open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts flatten_near_one_seed_parts)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_parts_checked_below_3166 {i : ℕ} (hi : i < nearOneSeedParts.length) :
    nearOneSeedParts[i]!.all nearOneSeedParentCheckBelow3166 = true := by
  have hi8 : i < 8 := hi
  interval_cases i
  · exact near_one_seed_part_below_3166_0
  · exact near_one_seed_part_below_3166_1
  · exact near_one_seed_part_below_3166_2
  · exact near_one_seed_part_below_3166_3
  · exact near_one_seed_part_below_3166_4
  · exact near_one_seed_part_below_3166_5
  · exact near_one_seed_part_below_3166_6
  · exact near_one_seed_part_below_3166_7

private theorem near_parent_checked_below_3166 {d : ℕ} (hd : d ∈ nearNinePrimeList) :
    nearOneSeedParentCheckBelow3166 d = true := by
  rw [← flatten_near_one_seed_parts] at hd
  obtain ⟨ds, hDs, hdDs⟩ := List.mem_flatten.mp hd
  obtain ⟨i, hi, hGet⟩ := List.mem_iff_getElem.mp hDs
  have hCheck : ds.all nearOneSeedParentCheckBelow3166 = true := by
    simpa only [getElem!_pos nearOneSeedParts i hi, hGet] using near_parts_checked_below_3166 hi
  exact List.all_eq_true.mp hCheck d hdDs

/-- A near successor with one earlier exterior and at most two core factors
cannot divide the raw eleven seed at one of the five admitted exponents. -/
theorem near_one_eleven_shape_not_dvd_below_3166 {t b c d j x : ℕ} {F : Finset ℕ}
    (hIndex : t ∈ elevenHalvesBelow3166)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ nearNinePrimeList) (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 2)
    (hj : j ≤ 23) (hProd : 2 * (d * ∏ f ∈ F, f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * ∏ f ∈ F, f) - 1) :
    ¬ x ∣ 11 ^ (2 * t) + 1 := by
  exact result_of_eleven_seed_product_check_below_3166 (near_parent_checked_below_3166 hd)
    hIndex (near_one_seed_product_mem (two_free_multiplier_mem hb hc hF hCard) hProd)
    (hj.trans (by decide : 23 ≤ 42)) hxLo hxHi hxOrder hxEq

#print axioms near_one_eleven_shape_not_dvd_below_3166

end OMA.Erdos1052Z11ElevenSeedShapesBelow3166
