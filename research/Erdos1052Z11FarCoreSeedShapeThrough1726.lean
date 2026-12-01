import Erdos1052Z11FarSeedProductOrderThrough1726
import Erdos1052Z11FarSmallBinaryMultiplierData

namespace OMA.Erdos1052Z11FarCoreSeedShapeThrough1726

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)
open OMA.Erdos1052Z11FarSeedProductOrderThrough1726
  (farSeedIndicesThrough1726 farSeedProductListCheck far_seed_product_list_check_append
    result_of_far_seed_product_list_check)

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 10000

private theorem check_take_drop {Ms : List ℕ} {n : ℕ}
    (hTake : farSeedProductListCheck (Ms.take n) = true)
    (hDrop : farSeedProductListCheck (Ms.drop n) = true) : farSeedProductListCheck Ms = true := by
  simpa only [List.take_append_drop] using far_seed_product_list_check_append hTake hDrop

private theorem common_core_check : farSeedProductListCheck farSmallBinaryCommonMultipliers = true :=
  check_take_drop (n := 242)
    (check_take_drop (n := 121) (by decide +kernel) (by decide +kernel))
    (check_take_drop (n := 121) (by decide +kernel) (by decide +kernel))

private theorem first_only_core_check :
    farSeedProductListCheck farSmallBinaryFirstOnlyMultipliers = true :=
  check_take_drop (n := 114) (by decide +kernel) (by decide +kernel)

private theorem second_only_core_check :
    farSeedProductListCheck farSmallBinarySecondOnlyMultipliers = true :=
  check_take_drop (n := 133) (by decide +kernel) (by decide +kernel)

private theorem core_list_check {b : ℕ} (_hb : b ∈ partners) :
    farSeedProductListCheck (farSmallBinaryCoreMultiplierList b) = true := by
  unfold farSmallBinaryCoreMultiplierList
  apply far_seed_product_list_check_append common_core_check
  split
  · exact first_only_core_check
  · exact second_only_core_check

/-- A far candidate whose successor is supported in the core cannot divide
any of the thirteen raw seeds once the necessary order condition holds. -/
theorem far_core_seed_shape_not_dvd_through_1726 {a t b j M x : ℕ}
    (hb : b ∈ partners) (hIdx : (a, t) ∈ farSeedIndicesThrough1726)
    (hM : M ∈ farSmallBinaryCoreMultiplierList b) (hj : j ≤ 42)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * M - 1) :
    ¬ x ∣ a ^ (2 * t) + 1 :=
  result_of_far_seed_product_list_check (core_list_check hb) hIdx hM hj hxLo hxHi hxOrder hxEq

#print axioms far_core_seed_shape_not_dvd_through_1726

end OMA.Erdos1052Z11FarCoreSeedShapeThrough1726
