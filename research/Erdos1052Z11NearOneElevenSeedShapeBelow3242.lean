import Erdos1052Z11NearOneElevenSeedShapeBelow3242Part1
import Erdos1052Z11NearOneElevenSeedShapeBelow3242Part2
import Erdos1052Z11NearOneElevenSeedShapeBelow3242Part3
import Erdos1052Z11NearOneElevenSeedShapeBelow3242Part4

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3242

open OMA.Erdos1052Z11SeedIndexDataBelow3242 (elevenHalvesBelow3242)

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

private theorem near_parts_checked_below_3242 {i : ℕ} (hi : i < nearOneSeedParts.length) :
    nearOneSeedParts[i]!.all nearOneSeedParentCheckBelow3242 = true := by
  have hi8 : i < 8 := hi
  interval_cases i
  · exact near_one_seed_part_below_3242_0
  · exact near_one_seed_part_below_3242_1
  · exact near_one_seed_part_below_3242_2
  · exact near_one_seed_part_below_3242_3
  · exact near_one_seed_part_below_3242_4
  · exact near_one_seed_part_below_3242_5
  · exact near_one_seed_part_below_3242_6
  · exact near_one_seed_part_below_3242_7

private theorem near_parent_checked_below_3242 {d : ℕ} (hd : d ∈ nearNinePrimeList) :
    nearOneSeedParentCheckBelow3242 d = true := by
  rw [← flatten_near_one_seed_parts] at hd
  obtain ⟨ds, hDs, hdDs⟩ := List.mem_flatten.mp hd
  obtain ⟨i, hi, hGet⟩ := List.mem_iff_getElem.mp hDs
  have hCheck : ds.all nearOneSeedParentCheckBelow3242 = true := by
    simpa only [getElem!_pos nearOneSeedParts i hi, hGet] using near_parts_checked_below_3242 hi
  exact List.all_eq_true.mp hCheck d hdDs

/-- A near successor with one earlier exterior and at most two core factors
cannot divide the raw eleven seed at one of the five admitted exponents. -/
theorem near_one_eleven_shape_not_dvd_below_3242 {t b c d j x : ℕ} {F : Finset ℕ}
    (hIndex : t ∈ elevenHalvesBelow3242)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ nearNinePrimeList) (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 2)
    (hj : j ≤ 23) (hProd : 2 * (d * ∏ f ∈ F, f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * ∏ f ∈ F, f) - 1) :
    ¬ x ∣ 11 ^ (2 * t) + 1 := by
  exact result_of_eleven_seed_product_check_below_3242 (near_parent_checked_below_3242 hd)
    hIndex (near_one_seed_product_mem (two_free_multiplier_mem hb hc hF hCard) hProd)
    (hj.trans (by decide : 23 ≤ 42)) hxLo hxHi hxOrder hxEq

#print axioms near_one_eleven_shape_not_dvd_below_3242

end OMA.Erdos1052Z11ElevenSeedShapesBelow3242
