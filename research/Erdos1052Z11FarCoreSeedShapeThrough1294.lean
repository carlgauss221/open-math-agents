import Erdos1052Z11FarSeedProductOrderThrough1294
import Erdos1052Z11FarSmallBinaryMultiplierData

namespace OMA.Erdos1052Z11FarCoreSeedShapeThrough1294

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)
open OMA.Erdos1052Z11FarSeedProductOrderThrough1294
  (farSeedIndicesThrough1294 farSeedProductListCheck far_seed_product_list_check_append
    result_of_far_seed_product_list_check)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 10000

private theorem common_core_check : farSeedProductListCheck farSmallBinaryCommonMultipliers = true := by
  decide +kernel

private theorem first_only_core_check :
    farSeedProductListCheck farSmallBinaryFirstOnlyMultipliers = true := by
  decide +kernel

private theorem second_only_core_check :
    farSeedProductListCheck farSmallBinarySecondOnlyMultipliers = true := by
  decide +kernel

private theorem core_list_check {b : ℕ} (_hb : b ∈ partners) :
    farSeedProductListCheck (farSmallBinaryCoreMultiplierList b) = true := by
  unfold farSmallBinaryCoreMultiplierList
  apply far_seed_product_list_check_append common_core_check
  split
  · exact first_only_core_check
  · exact second_only_core_check

/-- A far candidate whose successor is supported in the core cannot divide
any of the six raw seeds once the necessary order condition holds. -/
theorem far_core_seed_shape_not_dvd_through_1294 {a t b j M x : ℕ}
    (hb : b ∈ partners) (hIdx : (a, t) ∈ farSeedIndicesThrough1294)
    (hM : M ∈ farSmallBinaryCoreMultiplierList b) (hj : j ≤ 42)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * M - 1) :
    ¬ x ∣ a ^ (2 * t) + 1 :=
  result_of_far_seed_product_list_check (core_list_check hb) hIdx hM hj hxLo hxHi hxOrder hxEq

#print axioms far_core_seed_shape_not_dvd_through_1294

end OMA.Erdos1052Z11FarCoreSeedShapeThrough1294
