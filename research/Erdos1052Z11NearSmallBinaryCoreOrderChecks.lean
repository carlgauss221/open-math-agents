import Erdos1052Z11NearSmallBinaryCoreOrderData
import Erdos1052Z11FarSmallBinaryCoreOrderArithmetic

namespace OMA.Erdos1052Z11NearSmallBinaryCoreOrderChecks

open scoped BigOperators
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11FarSmallBinaryCoreOrderArithmetic
open OMA.Erdos1052Z11FarTwoBinaryIndexCatalogs (farSingleSophieTwoBinaryIndexList)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5600

private theorem checked_core_multipliers :
    smallCoreListCheck smallBinaryCoreMultiplierTree.toList = true := by
  decide +kernel

/-- A small binary divisor of the specified order cannot have a successor
supported entirely by the near core. -/
theorem near_small_binary_core_not_dvd {b c j : ℕ} {F : Finset ℕ} (hb : b ∈ partners)
    (hc : c ∈ closePrimes) (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 4) (hj : j ≤ 42)
    (hxLo : 58922351164924629223 ≤ 2 * 11 ^ j * (∏ d ∈ F, d) - 1)
    (hxHi : 2 * 11 ^ j * (∏ d ∈ F, d) - 1 < 10 ^ 45)
    (hOrder : (4 * 2557) ∣ (2 * 11 ^ j * (∏ d ∈ F, d) - 1) - 1) :
    ¬ (2 * 11 ^ j * (∏ d ∈ F, d) - 1) ∣ 2 ^ 5114 + 1 := by
  let M := ∏ d ∈ F, d
  have hSize : 2 * M ≤ 10 ^ 45 := calc
    _ ≤ 2 * 11 ^ j * M := Nat.mul_le_mul_right M
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    _ ≤ _ := by
      change 2 * 11 ^ j * M - 1 < 10 ^ 45 at hxHi
      omega
  have hM : M ∈ smallBinaryCoreMultiplierTree.toList :=
    small_binary_core_product_covered hb hc hF hCard hSize
  have hIndex : 2557 ∈ farSingleSophieTwoBinaryIndexList := by decide +kernel
  exact result_of_small_core_list_check checked_core_multipliers hIndex hM hj hxLo hxHi hOrder

#print axioms near_small_binary_core_not_dvd

end OMA.Erdos1052Z11NearSmallBinaryCoreOrderChecks
