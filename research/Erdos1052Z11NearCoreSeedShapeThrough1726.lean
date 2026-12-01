import Erdos1052Z11FarSeedProductOrderThrough1726
import Erdos1052Z11NearSmallBinaryCoreOrderData

namespace OMA.Erdos1052Z11NearCoreSeedShapeThrough1726

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearSmallBinaryCoreOrderChecks
  (smallBinaryCoreMultiplierTree small_binary_core_product_covered)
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

private theorem near_core_multipliers_checked :
    farSeedProductListCheck smallBinaryCoreMultiplierTree.toList = true :=
  check_take_drop (n := 523)
    (check_take_drop (n := 261)
      (check_take_drop (n := 130) (by decide +kernel) (by decide +kernel))
      (check_take_drop (n := 131) (by decide +kernel) (by decide +kernel)))
    (check_take_drop (n := 261)
      (check_take_drop (n := 130) (by decide +kernel) (by decide +kernel))
      (check_take_drop (n := 131) (by decide +kernel) (by decide +kernel)))

/-- A near candidate whose successor is supported in its enlarged core
cannot divide any raw seed in the three-nonseed window. -/
theorem near_core_seed_shape_not_dvd_through_1726 {a t b c j x : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hIdx : (a, t) ∈ farSeedIndicesThrough1726)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 4) (hj : j ≤ 42)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (∏ f ∈ F, f) - 1) :
    ¬ x ∣ a ^ (2 * t) + 1 := by
  let M := ∏ f ∈ F, f
  have hBound : 2 * M ≤ 10 ^ 45 := calc
    2 * M ≤ 2 * 11 ^ j * M := Nat.mul_le_mul_right M
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    _ ≤ 10 ^ 45 := by
      have hExpanded : 2 * 11 ^ j * M - 1 < 10 ^ 45 := hxEq ▸ hxHi
      omega
  have hM : M ∈ smallBinaryCoreMultiplierTree.toList :=
    small_binary_core_product_covered hb hc hF hCard hBound
  exact result_of_far_seed_product_list_check near_core_multipliers_checked
    hIdx hM hj hxLo hxHi hxOrder hxEq

#print axioms near_core_seed_shape_not_dvd_through_1726

end OMA.Erdos1052Z11NearCoreSeedShapeThrough1726
