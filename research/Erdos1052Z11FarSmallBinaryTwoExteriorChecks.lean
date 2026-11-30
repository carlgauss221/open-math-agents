import Erdos1052Z11FarSmallBinaryTwoExteriorFirstChecks
import Erdos1052Z11FarSmallBinaryTwoExteriorRestChecks

namespace OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarTwoBinaryIndexCatalogs (farSingleSophieTwoBinaryIndexList)
open OMA.Erdos1052Z11FarSmallBinaryCoreOrderArithmetic
  (smallCoreListCheck result_of_small_core_list_check)

private theorem two_exterior_products_checked :
    smallCoreListCheck (twoExteriorProducts twoExteriorLeftFactors) = true :=
  two_exterior_check_take_drop (n := 16) two_exterior_first_checked two_exterior_rest_checked

private theorem far_small_binary_two_exterior_not_dvd_of_lt {s d f j : ℕ}
    (hs : s ∈ farSingleSophieTwoBinaryIndexList)
    (hd : d ∈ farNinePrimeList) (hf : f ∈ farNinePrimeList) (hdf : d < f) (hj : j ≤ 4)
    (hxLo : 58922351164924629223 ≤ 2 * 11 ^ j * (d * f) - 1)
    (hxHi : 2 * 11 ^ j * (d * f) - 1 < 10 ^ 45)
    (hOrder : (4 * s) ∣ (2 * 11 ^ j * (d * f) - 1) - 1) :
    ¬ (2 * 11 ^ j * (d * f) - 1) ∣ 2 ^ (2 * s) + 1 := by
  have hCap : 2 * 11 ^ j * (d * f) ≤ 10 ^ 45 := by omega
  have hPow : 1 ≤ (11 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hScale : 2 ≤ 2 * 11 ^ j := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 hPow
  have hBound : 2 * (d * f) ≤ 10 ^ 45 := (Nat.mul_le_mul_right (d * f) hScale).trans hCap
  exact result_of_small_core_list_check two_exterior_products_checked hs
    (two_exterior_product_mem hd hf hdf hBound) (hj.trans (by decide)) hxLo hxHi hOrder

/-- A candidate supplied by two distinct far exteriors cannot divide the binary seed. -/
theorem far_small_binary_two_exterior_not_dvd {s d f j : ℕ}
    (hs : s ∈ farSingleSophieTwoBinaryIndexList)
    (hd : d ∈ farNinePrimeList) (hf : f ∈ farNinePrimeList) (hNe : d ≠ f) (hj : j ≤ 4)
    (hxLo : 58922351164924629223 ≤ 2 * 11 ^ j * (d * f) - 1)
    (hxHi : 2 * 11 ^ j * (d * f) - 1 < 10 ^ 45)
    (hOrder : (4 * s) ∣ (2 * 11 ^ j * (d * f) - 1) - 1) :
    ¬ (2 * 11 ^ j * (d * f) - 1) ∣ 2 ^ (2 * s) + 1 := by
  rcases lt_or_gt_of_ne hNe with hLt | hGt
  · exact far_small_binary_two_exterior_not_dvd_of_lt hs hd hf hLt hj hxLo hxHi hOrder
  · rw [Nat.mul_comm d f] at hxLo hxHi hOrder ⊢
    exact far_small_binary_two_exterior_not_dvd_of_lt hs hf hd hGt hj hxLo hxHi hOrder

#print axioms far_small_binary_two_exterior_not_dvd

end OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks
