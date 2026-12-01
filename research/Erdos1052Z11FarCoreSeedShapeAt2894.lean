import Erdos1052Z11SeedProductOrderAt2894
import Erdos1052Z11FarCoreSeedShapeBelow2764

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)
open OMA.Erdos1052Z11FarCoreSeedShapeBelow2764 (far_core_seed_shape_not_dvd_below_2764)

set_option maxRecDepth 22000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 16000

private theorem core_common_checked :
    seedProductListCheckAt2894 true farSmallBinaryCommonMultipliers = true :=
  (seed_product_check_take_drop_at_2894 (n := 242)
    (seed_product_check_take_drop_at_2894 (n := 121)
      (by decide +kernel)
      (by decide +kernel))
    (seed_product_check_take_drop_at_2894 (n := 121)
      (by decide +kernel)
      (by decide +kernel)))

private theorem core_first_only_checked :
    seedProductListCheckAt2894 true farSmallBinaryFirstOnlyMultipliers = true :=
  (seed_product_check_take_drop_at_2894 (n := 114)
    (by decide +kernel)
    (by decide +kernel))

private theorem core_second_only_checked :
    seedProductListCheckAt2894 true farSmallBinarySecondOnlyMultipliers = true :=
  (seed_product_check_take_drop_at_2894 (n := 133)
    (by decide +kernel)
    (by decide +kernel))

private theorem core_list_check {b : ℕ} (_hb : b ∈ partners) :
    seedProductListCheckAt2894 true (farSmallBinaryCoreMultiplierList b) = true := by
  unfold farSmallBinaryCoreMultiplierList seedProductListCheckAt2894
  rw [List.all_append]
  change (seedProductListCheckAt2894 true farSmallBinaryCommonMultipliers && _) = true
  rw [core_common_checked]
  simp only [Bool.true_and]
  split
  · exact core_first_only_checked
  · exact core_second_only_checked

/-- The core-factor successor shapes exclude divisibility of all seed rows below the cutoff. -/
theorem far_core_seed_shape_not_dvd_at_2894 {a t b j M x : ℕ}
    (hb : b ∈ partners) (hIdx : (a, t) ∈ seedIndicesAt2894)
    (hM : M ∈ farSmallBinaryCoreMultiplierList b) (hj : j ≤ 42)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * M - 1) :
    ¬ x ∣ a ^ (2 * t) + 1 := by
  rcases seed_index_cases_at_2894 hIdx with hOld | hNew
  · exact far_core_seed_shape_not_dvd_below_2764 hb hOld hM hj hxLo hxHi hxOrder hxEq
  · exact result_of_seed_product_check_at_2894 (core_list_check hb) hNew hM hj hxLo hxHi hxOrder hxEq

#print axioms far_core_seed_shape_not_dvd_at_2894

end OMA.Erdos1052Z11SeedShapesAt2894
