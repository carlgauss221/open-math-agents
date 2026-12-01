import Erdos1052Z11NearOneSeedShapeBelow2764Part1
import Erdos1052Z11NearOneSeedShapeBelow2764Part2
import Erdos1052Z11NearOneSeedShapeBelow2764Part3
import Erdos1052Z11NearOneSeedShapeBelow2764Part4
import Erdos1052Z11NearOneSeedShapeBelow2764Part5
import Erdos1052Z11NearOneSeedShapeBelow2764Part6
import Erdos1052Z11NearOneSeedShapeBelow2764Part7
import Erdos1052Z11NearOneSeedShapeBelow2764Part8
import Erdos1052Z11NearOneSeedShapeBelow2764Part9
import Erdos1052Z11NearOneSeedShapeBelow2764Part10
import Erdos1052Z11NearOneSeedShapeBelow2764Part11
import Erdos1052Z11NearOneSeedShapeBelow2764Part12
import Erdos1052Z11NearOneSeedShapeBelow2764Part13
import Erdos1052Z11NearOneSeedShapeBelow2764Part14
import Erdos1052Z11NearOneSeedShapeBelow2764Part15
import Erdos1052Z11NearOneSeedShapeBelow2764Part16
import Erdos1052Z11NearOneSeedShapeBelow2764Part17
import Erdos1052Z11NearOneSeedShapeBelow2764Part18
import Erdos1052Z11NearOneSeedShapeBelow2764Part19
import Erdos1052Z11NearOneSeedShapeBelow2764Part20
import Erdos1052Z11NearOneSeedShapeBelow2764Part21
import Erdos1052Z11NearOneSeedShapeBelow2362

namespace OMA.Erdos1052Z11NearOneSeedShapeBelow2764

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearSmallBinaryOneExteriorChecks (two_free_multiplier_mem)
open OMA.Erdos1052Z11NearOneSeedShapeThrough1726 (near_one_seed_product_mem)
open OMA.Erdos1052Z11NearOneSeedShapeBelow2362
  (nearOneSeedParts flatten_near_one_seed_parts near_one_seed_shape_not_dvd_below_2362)
open OMA.Erdos1052Z11SeedProductOrderBelow2764
  (seedIndicesBelow2764 seed_index_mem_split result_of_seed_product_list_check)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_parts_checked {i : ℕ} (hi : i < nearOneSeedParts.length) :
    nearOneSeedParts[i]!.all nearOneSeedParentCheck = true := by
  have hi8 : i < 8 := hi
  interval_cases i
  · exact near_one_seed_part_checked (i := 0) (n := 893) (by decide +kernel)
      (@near_one_seed_part_range_check_append 0 0 234 659
      (@near_one_seed_part_range_check_append 0 0 90 144
        (@near_one_seed_part_range_check_append 0 0 41 49
          (@near_one_seed_part_range_check_append 0 0 19 22
            (near_one_seed_range_0_000_checked)
            (near_one_seed_range_0_019_checked))
          (@near_one_seed_part_range_check_append 0 41 23 26
            (near_one_seed_range_0_041_checked)
            (near_one_seed_range_0_064_checked)))
        (@near_one_seed_part_range_check_append 0 90 62 82
          (@near_one_seed_part_range_check_append 0 90 30 32
            (near_one_seed_range_0_090_checked)
            (near_one_seed_range_0_120_checked))
          (@near_one_seed_part_range_check_append 0 152 36 46
            (near_one_seed_range_0_152_checked)
            (near_one_seed_range_0_188_checked))))
      (@near_one_seed_part_range_check_append 0 234 315 344
        (@near_one_seed_part_range_check_append 0 234 138 177
          (@near_one_seed_part_range_check_append 0 234 58 80
            (near_one_seed_range_0_234_checked)
            (near_one_seed_range_0_292_checked))
          (@near_one_seed_part_range_check_append 0 372 86 91
            (near_one_seed_range_0_372_checked)
            (near_one_seed_range_0_458_checked)))
        (@near_one_seed_part_range_check_append 0 549 211 133
          (@near_one_seed_part_range_check_append 0 549 105 106
            (near_one_seed_range_0_549_checked)
            (near_one_seed_range_0_654_checked))
          (@near_one_seed_part_range_check_append 0 760 106 27
            (near_one_seed_range_0_760_checked)
            (near_one_seed_range_0_866_checked)))))
  · exact near_one_seed_part_checked (i := 1) (n := 894) (by decide +kernel)
      (@near_one_seed_part_range_check_append 1 0 481 413
      (@near_one_seed_part_range_check_append 1 0 231 250
        (@near_one_seed_part_range_check_append 1 0 110 121
          (near_one_seed_range_1_000_checked)
          (near_one_seed_range_1_110_checked))
        (@near_one_seed_part_range_check_append 1 231 125 125
          (near_one_seed_range_1_231_checked)
          (near_one_seed_range_1_356_checked)))
      (@near_one_seed_part_range_check_append 1 481 250 163
        (@near_one_seed_part_range_check_append 1 481 125 125
          (near_one_seed_range_1_481_checked)
          (near_one_seed_range_1_606_checked))
        (@near_one_seed_part_range_check_append 1 731 125 38
          (near_one_seed_range_1_731_checked)
          (near_one_seed_range_1_856_checked))))
  · exact near_one_seed_part_checked (i := 2) (n := 894) (by decide +kernel)
      (@near_one_seed_part_range_check_append 2 0 434 460
      (@near_one_seed_part_range_check_append 2 0 128 306
        (near_one_seed_range_2_000_checked)
        (@near_one_seed_part_range_check_append 2 128 153 153
          (near_one_seed_range_2_128_checked)
          (near_one_seed_range_2_281_checked)))
      (@near_one_seed_part_range_check_append 2 434 153 307
        (near_one_seed_range_2_434_checked)
        (@near_one_seed_part_range_check_append 2 587 153 154
          (near_one_seed_range_2_587_checked)
          (near_one_seed_range_2_740_checked))))
  · exact near_one_seed_part_checked (i := 3) (n := 894) (by decide +kernel)
      (@near_one_seed_part_range_check_append 3 0 344 550
      (@near_one_seed_part_range_check_append 3 0 172 172
        (near_one_seed_range_3_000_checked)
        (near_one_seed_range_3_172_checked))
      (@near_one_seed_part_range_check_append 3 344 175 375
        (near_one_seed_range_3_344_checked)
        (@near_one_seed_part_range_check_append 3 519 203 172
          (near_one_seed_range_3_519_checked)
          (near_one_seed_range_3_722_checked))))
  · exact near_one_seed_part_checked (i := 4) (n := 893) (by decide +kernel)
      (@near_one_seed_part_range_check_append 4 0 230 663
      (near_one_seed_range_4_000_checked)
      (@near_one_seed_part_range_check_append 4 230 240 423
        (near_one_seed_range_4_230_checked)
        (near_one_seed_range_4_470_checked)))
  · exact near_one_seed_part_checked (i := 5) (n := 894) (by decide +kernel)
      (near_one_seed_range_5_000_checked)
  · exact near_one_seed_part_checked (i := 6) (n := 894) (by decide +kernel)
      (near_one_seed_range_6_000_checked)
  · exact near_one_seed_part_checked (i := 7) (n := 894) (by decide +kernel)
      (near_one_seed_range_7_000_checked)

private theorem near_parent_checked {d : ℕ} (hd : d ∈ nearNinePrimeList) :
    nearOneSeedParentCheck d = true := by
  rw [← flatten_near_one_seed_parts] at hd
  obtain ⟨ds, hDs, hdDs⟩ := List.mem_flatten.mp hd
  obtain ⟨i, hi, hGet⟩ := List.mem_iff_getElem.mp hDs
  have hCheck : ds.all nearOneSeedParentCheck = true := by
    simpa only [getElem!_pos nearOneSeedParts i hi, hGet] using near_parts_checked hi
  exact List.all_eq_true.mp hCheck d hdDs

/-- A terminal candidate with one earlier near exterior and at most two available core
factors cannot divide any raw seed in the certified index list. -/
theorem near_one_seed_shape_not_dvd_below_2764 {a t b c d j x : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hIdx : (a, t) ∈ seedIndicesBelow2764)
    (hd : d ∈ nearNinePrimeList) (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 2)
    (hj : j ≤ 23) (hProd : 2 * (d * ∏ f ∈ F, f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * ∏ f ∈ F, f) - 1) :
    ¬ x ∣ a ^ (2 * t) + 1 := by
  rcases seed_index_mem_split hIdx with hOld | hNew
  · exact near_one_seed_shape_not_dvd_below_2362 hb hc hOld hd hF hCard hj hProd
      hxLo hxHi hxOrder hxEq
  exact result_of_seed_product_list_check (near_parent_checked hd) hNew
    (near_one_seed_product_mem (two_free_multiplier_mem hb hc hF hCard) hProd)
    (hj.trans (by decide : 23 ≤ 42)) hxLo hxHi hxOrder hxEq

#print axioms near_one_seed_shape_not_dvd_below_2764

end OMA.Erdos1052Z11NearOneSeedShapeBelow2764
