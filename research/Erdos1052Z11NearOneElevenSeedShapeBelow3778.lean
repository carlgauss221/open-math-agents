import Erdos1052Z11NearOneElevenSeedShapeBelow3778Checks1
import Erdos1052Z11NearOneElevenSeedShapeBelow3778Checks2
import Erdos1052Z11NearOneElevenSeedShapeBelow3778Checks3
import Erdos1052Z11NearOneElevenSeedShapeBelow3778Checks4
import Erdos1052Z11NearOneElevenSeedShapeBelow3778Checks5
import Erdos1052Z11NearOneElevenSeedShapeBelow3778Checks6
import Erdos1052Z11NearOneElevenSeedShapeBelow3778Checks7
import Erdos1052Z11NearOneElevenSeedShapeBelow3778Checks8
import Erdos1052Z11NearOneElevenSeedShapeBelow3778Checks9
import Erdos1052Z11NearOneElevenSeedShapeBelow3778Checks10

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3778

open OMA.Erdos1052Z11SeedIndexDataBelow3778 (elevenHalvesBelow3778)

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

private theorem near_one_seed_part_below_3778_0 :
    nearOneSeedParts[0]!.all nearOneSeedParentCheckBelow3778 = true :=
  near_one_seed_part_checked_below_3778 (i := 0) (n := 893) (by decide +kernel)
    (near_one_seed_part_range_append_below_3778 (part := 0) (start := 0) (n := 303) (m := 590)
      (near_one_seed_part_range_append_below_3778 (part := 0) (start := 0) (n := 106) (m := 197)
        near_one_seed_fragment_below_3778_0_0
        near_one_seed_fragment_below_3778_0_106)
      (near_one_seed_part_range_append_below_3778 (part := 0) (start := 303) (n := 387) (m := 203)
        near_one_seed_fragment_below_3778_0_303
        near_one_seed_fragment_below_3778_0_690))

private theorem near_one_seed_part_below_3778_1 :
    nearOneSeedParts[1]!.all nearOneSeedParentCheckBelow3778 = true :=
  near_one_seed_part_checked_below_3778 (i := 1) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_below_3778 (part := 1) (start := 0) (n := 502) (m := 392)
      near_one_seed_fragment_below_3778_1_0
      near_one_seed_fragment_below_3778_1_502)

private theorem near_one_seed_part_below_3778_2 :
    nearOneSeedParts[2]!.all nearOneSeedParentCheckBelow3778 = true :=
  near_one_seed_part_checked_below_3778 (i := 2) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_below_3778 (part := 2) (start := 0) (n := 614) (m := 280)
      near_one_seed_fragment_below_3778_2_0
      near_one_seed_fragment_below_3778_2_614)

private theorem near_one_seed_part_below_3778_3 :
    nearOneSeedParts[3]!.all nearOneSeedParentCheckBelow3778 = true :=
  near_one_seed_part_checked_below_3778 (i := 3) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_below_3778 (part := 3) (start := 0) (n := 762) (m := 132)
      near_one_seed_fragment_below_3778_3_0
      near_one_seed_fragment_below_3778_3_762)

private theorem near_one_seed_part_below_3778_4 :
    nearOneSeedParts[4]!.all nearOneSeedParentCheckBelow3778 = true :=
  near_one_seed_part_checked_below_3778 (i := 4) (n := 893) (by decide +kernel)
    near_one_seed_fragment_below_3778_4_0

private theorem near_one_seed_part_below_3778_5 :
    nearOneSeedParts[5]!.all nearOneSeedParentCheckBelow3778 = true :=
  near_one_seed_part_checked_below_3778 (i := 5) (n := 894) (by decide +kernel)
    near_one_seed_fragment_below_3778_5_0

private theorem near_one_seed_part_below_3778_6 :
    nearOneSeedParts[6]!.all nearOneSeedParentCheckBelow3778 = true :=
  near_one_seed_part_checked_below_3778 (i := 6) (n := 894) (by decide +kernel)
    near_one_seed_fragment_below_3778_6_0

private theorem near_one_seed_part_below_3778_7 :
    nearOneSeedParts[7]!.all nearOneSeedParentCheckBelow3778 = true :=
  near_one_seed_part_checked_below_3778 (i := 7) (n := 894) (by decide +kernel)
    near_one_seed_fragment_below_3778_7_0

private theorem near_parts_checked_below_3778 {i : ℕ} (hi : i < nearOneSeedParts.length) :
    nearOneSeedParts[i]!.all nearOneSeedParentCheckBelow3778 = true := by
  have hi8 : i < 8 := hi
  interval_cases i
  · exact near_one_seed_part_below_3778_0
  · exact near_one_seed_part_below_3778_1
  · exact near_one_seed_part_below_3778_2
  · exact near_one_seed_part_below_3778_3
  · exact near_one_seed_part_below_3778_4
  · exact near_one_seed_part_below_3778_5
  · exact near_one_seed_part_below_3778_6
  · exact near_one_seed_part_below_3778_7

private theorem near_parent_checked_below_3778 {d : ℕ} (hd : d ∈ nearNinePrimeList) :
    nearOneSeedParentCheckBelow3778 d = true := by
  rw [← flatten_near_one_seed_parts] at hd
  obtain ⟨ds, hDs, hdDs⟩ := List.mem_flatten.mp hd
  obtain ⟨i, hi, hGet⟩ := List.mem_iff_getElem.mp hDs
  have hCheck : ds.all nearOneSeedParentCheckBelow3778 = true := by
    simpa only [getElem!_pos nearOneSeedParts i hi, hGet] using near_parts_checked_below_3778 hi
  exact List.all_eq_true.mp hCheck d hdDs

/-- A near successor with one earlier exterior and at most two core factors
cannot divide the raw eleven seed at an admitted exponent. -/
theorem near_one_eleven_shape_not_dvd_below_3778 {t b c d j x : ℕ} {F : Finset ℕ}
    (hIndex : t ∈ elevenHalvesBelow3778)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ nearNinePrimeList) (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 2)
    (hj : j ≤ 23) (hProd : 2 * (d * ∏ f ∈ F, f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * ∏ f ∈ F, f) - 1) :
    ¬ x ∣ 11 ^ (2 * t) + 1 := by
  exact result_of_eleven_seed_product_check_below_3778 (near_parent_checked_below_3778 hd)
    hIndex (near_one_seed_product_mem (two_free_multiplier_mem hb hc hF hCard) hProd)
    (hj.trans (by decide : 23 ≤ 42)) hxLo hxHi hxOrder hxEq

#print axioms near_one_eleven_shape_not_dvd_below_3778

end OMA.Erdos1052Z11ElevenSeedShapesBelow3778
