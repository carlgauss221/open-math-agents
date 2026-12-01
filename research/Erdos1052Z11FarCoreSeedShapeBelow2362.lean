import Erdos1052Z11FarCoreSeedShapeThrough1726
import Erdos1052Z11SeedProductOrderBelow2362
import Erdos1052Z11FarSmallBinaryMultiplierData

namespace OMA.Erdos1052Z11FarCoreSeedShapeBelow2362

open OMA.Erdos1052Z11FarCoreSeedShapeThrough1726 (far_core_seed_shape_not_dvd_through_1726)
open OMA.Erdos1052Z11SeedProductOrderBelow2362 (seed_index_mem_split)

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)
open OMA.Erdos1052Z11SeedProductOrderBelow2362
  (seedIndicesBelow2362 seedProductListCheck seed_product_list_check_append
    result_of_seed_product_list_check)

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 12000

private theorem check_take_drop {Ms : List ℕ} {n : ℕ}
    (hTake : seedProductListCheck (Ms.take n) = true)
    (hDrop : seedProductListCheck (Ms.drop n) = true) : seedProductListCheck Ms = true := by
  simpa only [List.take_append_drop] using seed_product_list_check_append hTake hDrop

private theorem common_core_check : seedProductListCheck farSmallBinaryCommonMultipliers = true :=
  check_take_drop (n := 242)
    (check_take_drop (n := 121) (by decide +kernel) (by decide +kernel))
    (check_take_drop (n := 121) (by decide +kernel) (by decide +kernel))

private theorem first_only_core_check :
    seedProductListCheck farSmallBinaryFirstOnlyMultipliers = true :=
  check_take_drop (n := 114) (by decide +kernel) (by decide +kernel)

private theorem second_only_core_check :
    seedProductListCheck farSmallBinarySecondOnlyMultipliers = true :=
  check_take_drop (n := 133) (by decide +kernel) (by decide +kernel)

private theorem core_list_check {b : ℕ} (_hb : b ∈ partners) :
    seedProductListCheck (farSmallBinaryCoreMultiplierList b) = true := by
  unfold farSmallBinaryCoreMultiplierList
  apply seed_product_list_check_append common_core_check
  split
  · exact first_only_core_check
  · exact second_only_core_check

/-- The core-factor successor shapes exclude divisibility of all seed rows below the cutoff. -/
theorem far_core_seed_shape_not_dvd_below_2362 {a t b j M x : ℕ}
    (hb : b ∈ partners) (hIdx : (a, t) ∈ seedIndicesBelow2362)
    (hM : M ∈ farSmallBinaryCoreMultiplierList b) (hj : j ≤ 42)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * M - 1) :
    ¬ x ∣ a ^ (2 * t) + 1 := by
  rcases seed_index_mem_split hIdx with hOld | hNew
  · exact far_core_seed_shape_not_dvd_through_1726 hb hOld hM hj hxLo hxHi hxOrder hxEq
  · exact result_of_seed_product_list_check (core_list_check hb) hNew hM hj hxLo hxHi hxOrder hxEq

#print axioms far_core_seed_shape_not_dvd_below_2362

end OMA.Erdos1052Z11FarCoreSeedShapeBelow2362
