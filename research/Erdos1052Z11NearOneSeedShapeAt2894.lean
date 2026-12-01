import Erdos1052Z11NearOneSeedShapeAt2894Part1
import Erdos1052Z11NearOneSeedShapeAt2894Part2
import Erdos1052Z11NearOneSeedShapeAt2894Part3
import Erdos1052Z11NearOneSeedShapeAt2894Part4
import Erdos1052Z11NearOneSeedShapeAt2894Part5
import Erdos1052Z11NearOneSeedShapeAt2894Part6
import Erdos1052Z11NearOneSeedShapeAt2894Part7
import Erdos1052Z11NearOneSeedShapeAt2894Part8

namespace OMA.Erdos1052Z11SeedShapesAt2894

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

private theorem near_parts_checked_at_2894 {i : ℕ} (hi : i < nearOneSeedParts.length) :
    nearOneSeedParts[i]!.all nearOneSeedParentCheckAt2894 = true := by
  have hi8 : i < 8 := hi
  interval_cases i
  · exact near_one_seed_part_at_2894_0
  · exact near_one_seed_part_at_2894_1
  · exact near_one_seed_part_at_2894_2
  · exact near_one_seed_part_at_2894_3
  · exact near_one_seed_part_at_2894_4
  · exact near_one_seed_part_at_2894_5
  · exact near_one_seed_part_at_2894_6
  · exact near_one_seed_part_at_2894_7

private theorem near_parent_checked_at_2894 {d : ℕ} (hd : d ∈ nearNinePrimeList) :
    nearOneSeedParentCheckAt2894 d = true := by
  rw [← flatten_near_one_seed_parts] at hd
  obtain ⟨ds, hDs, hdDs⟩ := List.mem_flatten.mp hd
  obtain ⟨i, hi, hGet⟩ := List.mem_iff_getElem.mp hDs
  have hCheck : ds.all nearOneSeedParentCheckAt2894 = true := by
    simpa only [getElem!_pos nearOneSeedParts i hi, hGet] using near_parts_checked_at_2894 hi
  exact List.all_eq_true.mp hCheck d hdDs

/-- A terminal candidate with one earlier near exterior and at most two available core
factors cannot divide any raw seed in the certified index list. -/
theorem near_one_eleven_shape_not_dvd_at_2894 {b c d j x : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ nearNinePrimeList) (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 2)
    (hj : j ≤ 23) (hProd : 2 * (d * ∏ f ∈ F, f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * 1447 ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * ∏ f ∈ F, f) - 1) :
    ¬ x ∣ 11 ^ 2894 + 1 := by
  exact result_of_seed_product_check_at_2894 (near_parent_checked_at_2894 hd)
    (by decide : (11, 1447) ∈ newSeedIndicesAt2894 false)
    (near_one_seed_product_mem (two_free_multiplier_mem hb hc hF hCard) hProd)
    (hj.trans (by decide : 23 ≤ 42)) hxLo hxHi hxOrder hxEq

#print axioms near_one_eleven_shape_not_dvd_at_2894

end OMA.Erdos1052Z11SeedShapesAt2894
