import Erdos1052Z11SeedProductOrderAt2894
import Erdos1052Z11NearSmallBinaryCoreOrderChecks

namespace OMA.Erdos1052Z11SeedShapesAt2894

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearSmallBinaryCoreOrderChecks
  (smallBinaryCoreMultiplierTree small_binary_core_product_covered)

set_option maxRecDepth 22000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 16000

private theorem near_core_multipliers_checked :
    seedProductListCheckAt2894 false smallBinaryCoreMultiplierTree.toList = true :=
  (seed_product_check_take_drop_at_2894 (n := 524)
    (seed_product_check_take_drop_at_2894 (n := 262)
      (seed_product_check_take_drop_at_2894 (n := 131)
        (by decide +kernel)
        (by decide +kernel))
      (seed_product_check_take_drop_at_2894 (n := 131)
        (by decide +kernel)
        (by decide +kernel)))
    (seed_product_check_take_drop_at_2894 (n := 262)
      (seed_product_check_take_drop_at_2894 (n := 131)
        (by decide +kernel)
        (by decide +kernel))
      (seed_product_check_take_drop_at_2894 (n := 131)
        (by decide +kernel)
        (by decide +kernel))))

/-- A near successor supported entirely by its enlarged core cannot divide the
raw eleven seed at exponent 2894. -/
theorem near_core_eleven_shape_not_dvd_at_2894 {b c j x : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 4) (hj : j ≤ 42)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * 1447 ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (∏ f ∈ F, f) - 1) :
    ¬ x ∣ 11 ^ 2894 + 1 := by
  let M := ∏ f ∈ F, f
  have hBound : 2 * M ≤ 10 ^ 45 := calc
    2 * M ≤ 2 * 11 ^ j * M := Nat.mul_le_mul_right M
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    _ ≤ 10 ^ 45 := by
      have hExpanded : 2 * 11 ^ j * M - 1 < 10 ^ 45 := hxEq ▸ hxHi
      omega
  have hM : M ∈ smallBinaryCoreMultiplierTree.toList :=
    small_binary_core_product_covered hb hc hF hCard hBound
  exact result_of_seed_product_check_at_2894 near_core_multipliers_checked
    (by decide : (11, 1447) ∈ newSeedIndicesAt2894 false) hM hj hxLo hxHi hxOrder hxEq

#print axioms near_core_eleven_shape_not_dvd_at_2894

end OMA.Erdos1052Z11SeedShapesAt2894
