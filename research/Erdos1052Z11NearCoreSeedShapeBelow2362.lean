import Erdos1052Z11SeedProductOrderBelow2362
import Erdos1052Z11NearCoreSeedShapeThrough1726
import Erdos1052Z11NearSmallBinaryCoreOrderData

namespace OMA.Erdos1052Z11NearCoreSeedShapeBelow2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearSmallBinaryCoreOrderChecks
  (smallBinaryCoreMultiplierTree small_binary_core_product_covered)
open OMA.Erdos1052Z11NearCoreSeedShapeThrough1726 (near_core_seed_shape_not_dvd_through_1726)
open OMA.Erdos1052Z11SeedProductOrderBelow2362
  (seedIndicesBelow2362 seedProductListCheck seed_product_list_check_append
    result_of_seed_product_list_check seed_index_mem_split)

set_option maxRecDepth 22000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 12000

private theorem check_take_drop {Ms : List ℕ} {n : ℕ}
    (hTake : seedProductListCheck (Ms.take n) = true)
    (hDrop : seedProductListCheck (Ms.drop n) = true) : seedProductListCheck Ms = true := by
  simpa only [List.take_append_drop] using seed_product_list_check_append hTake hDrop

private theorem near_core_multipliers_checked :
    seedProductListCheck smallBinaryCoreMultiplierTree.toList = true :=
  check_take_drop (n := 523)
    (check_take_drop (n := 261)
      (check_take_drop (n := 130)
        (check_take_drop (n := 65) (by decide +kernel) (by decide +kernel))
        (check_take_drop (n := 65) (by decide +kernel) (by decide +kernel)))
      (check_take_drop (n := 131)
        (check_take_drop (n := 65) (by decide +kernel) (by decide +kernel))
        (check_take_drop (n := 65) (by decide +kernel) (by decide +kernel))))
    (check_take_drop (n := 261)
      (check_take_drop (n := 130)
        (check_take_drop (n := 65) (by decide +kernel) (by decide +kernel))
        (check_take_drop (n := 65) (by decide +kernel) (by decide +kernel)))
      (check_take_drop (n := 131)
        (check_take_drop (n := 65) (by decide +kernel) (by decide +kernel))
        (check_take_drop (n := 65) (by decide +kernel) (by decide +kernel))))

/-- A near candidate supplied entirely by its enlarged core cannot divide any
of the raw seeds allowed in the remaining window. -/
theorem near_core_seed_shape_not_dvd_below_2362 {a t b c j x : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hIdx : (a, t) ∈ seedIndicesBelow2362)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 4) (hj : j ≤ 42)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (∏ f ∈ F, f) - 1) :
    ¬ x ∣ a ^ (2 * t) + 1 := by
  rcases seed_index_mem_split hIdx with hOld | hAdditional
  · exact near_core_seed_shape_not_dvd_through_1726 hb hc hOld hF hCard hj hxLo hxHi hxOrder hxEq
  · let M := ∏ f ∈ F, f
    have hBound : 2 * M ≤ 10 ^ 45 := calc
      2 * M ≤ 2 * 11 ^ j * M := Nat.mul_le_mul_right M
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
      _ ≤ 10 ^ 45 := by
        have hExpanded : 2 * 11 ^ j * M - 1 < 10 ^ 45 := hxEq ▸ hxHi
        omega
    have hM : M ∈ smallBinaryCoreMultiplierTree.toList :=
      small_binary_core_product_covered hb hc hF hCard hBound
    exact result_of_seed_product_list_check near_core_multipliers_checked
      hAdditional hM hj hxLo hxHi hxOrder hxEq

#print axioms near_core_seed_shape_not_dvd_below_2362

end OMA.Erdos1052Z11NearCoreSeedShapeBelow2362
