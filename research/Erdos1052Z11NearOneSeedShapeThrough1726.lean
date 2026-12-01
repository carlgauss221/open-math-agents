import Erdos1052Z11NearOneSeedShapeThrough1726Part1
import Erdos1052Z11NearOneSeedShapeThrough1726Part2
import Erdos1052Z11NearOneSeedShapeThrough1726Part3
import Erdos1052Z11NearOneSeedShapeThrough1726Part4
import Erdos1052Z11NearOneSeedShapeThrough1726Part5
import Erdos1052Z11NearOneSeedShapeThrough1726Part6
import Erdos1052Z11NearOneSeedShapeThrough1726Part7
import Erdos1052Z11NearOneSeedShapeThrough1726Part8
import Erdos1052Z11NearOneSeedShapeThrough1726Part9
import Erdos1052Z11NearOneSeedShapeThrough1726Part10
import Erdos1052Z11NearOneSeedShapeThrough1726Part11
import Erdos1052Z11NearOneSeedShapeThrough1726Part12
import Erdos1052Z11NearOneSeedShapeThrough1726Part13
import Erdos1052Z11NearOneSeedShapeThrough1726Part14
import Erdos1052Z11NearOneSeedShapeThrough1726Part15
import Erdos1052Z11NearOneSeedShapeThrough1726Part16
import Erdos1052Z11NearOneSeedShapeThrough1726Part17
import Erdos1052Z11NearOneSeedShapeThrough1726Part18
import Erdos1052Z11NearOneSeedShapeThrough1726Part19

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearNineCatalogData
  (nearNinePrimeTree nearNinePrimeList near_nine_prime_tree_valid near_nine_prime_catalog_length)
open OMA.Erdos1052Z11NearSmallBinaryOneExteriorChecks (two_free_multiplier_mem)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarSeedProductOrderThrough1726
  (farSeedIndicesThrough1726 result_of_far_seed_product_list_check)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem near_one_seed_range_checked : nearOneSeedRangeCheck 0 7150 = true :=
  @near_one_seed_range_check_append 0 1330 5820
    (@near_one_seed_range_check_append 0 255 1075
      (@near_one_seed_range_check_append 0 96 159
        (@near_one_seed_range_check_append 0 43 53
          (near_one_seed_checked_part_1)
          (near_one_seed_checked_part_2))
        (@near_one_seed_range_check_append 96 67 92
          (near_one_seed_checked_part_3)
          (near_one_seed_checked_part_4)))
      (@near_one_seed_range_check_append 255 357 718
        (@near_one_seed_range_check_append 255 160 197
          (near_one_seed_checked_part_5)
          (near_one_seed_checked_part_6))
        (@near_one_seed_range_check_append 612 222 496
          (near_one_seed_checked_part_7)
          (@near_one_seed_range_check_append 834 234 262
            (near_one_seed_checked_part_8)
            (near_one_seed_checked_part_9)))))
    (@near_one_seed_range_check_append 1330 1505 4315
      (@near_one_seed_range_check_append 1330 524 981
        (@near_one_seed_range_check_append 1330 262 262
          (near_one_seed_checked_part_10)
          (near_one_seed_checked_part_11))
        (@near_one_seed_range_check_append 1854 311 670
          (near_one_seed_checked_part_12)
          (@near_one_seed_range_check_append 2165 322 348
            (near_one_seed_checked_part_13)
            (near_one_seed_checked_part_14))))
      (@near_one_seed_range_check_append 2835 820 3495
        (@near_one_seed_range_check_append 2835 365 455
          (near_one_seed_checked_part_15)
          (near_one_seed_checked_part_16))
        (@near_one_seed_range_check_append 3655 536 2959
          (near_one_seed_checked_part_17)
          (@near_one_seed_range_check_append 4191 2532 427
            (near_one_seed_checked_part_18)
            (near_one_seed_checked_part_19)))))

/-- A terminal candidate using one earlier near exterior prime and at most
two available factors cannot divide a seed from the certified index list. -/
theorem near_one_seed_shape_not_dvd_through_1726 {a t b c d j x : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hIdx : (a, t) ∈ farSeedIndicesThrough1726)
    (hd : d ∈ nearNinePrimeList) (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 2)
    (hj : j ≤ 23) (hProd : 2 * (d * ∏ f ∈ F, f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * ∏ f ∈ F, f) - 1) :
    ¬ x ∣ a ^ (2 * t) + 1 := by
  obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hd
  have hiRange : i ∈ List.range' 0 7150 := by
    apply List.mem_range'_1.mpr
    refine ⟨Nat.zero_le _, ?_⟩
    simpa only [Nat.zero_add, near_nine_prime_catalog_length] using hi
  have hCheck := List.all_eq_true.mp near_one_seed_range_checked i hiRange
  have hParent : (nearNinePrimeTree.atIndex i).getD 0 = d := by
    rw [CoreTree.at_index_eq_get near_nine_prime_tree_valid]
    change nearNinePrimeList[i]?.getD 0 = d
    rw [List.getElem?_eq_getElem hi]
    exact hAt
  rw [hParent] at hCheck
  exact result_of_far_seed_product_list_check hCheck hIdx
    (near_one_seed_product_mem (two_free_multiplier_mem hb hc hF hCard) hProd)
    (hj.trans (by decide : 23 ≤ 42)) hxLo hxHi hxOrder hxEq

#print axioms near_one_seed_shape_not_dvd_through_1726

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
