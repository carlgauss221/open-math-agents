import Erdos1052Z11ElevenSeedProductOrderAt2918
import Erdos1052Z11DivisorsAfterSmallestPairsCore41
import Erdos1052Z11FarSmallBinaryMultiplierData
import Erdos1052Z11FarSmallBinaryTwoExteriorArithmetic

namespace OMA.Erdos1052Z11ElevenSeedShapesAt2918

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks
  (twoExteriorLeftFactors twoExteriorProducts two_exterior_product_mem)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem core_common_checked :
    elevenSeedProductListCheckAt2918 farSmallBinaryCommonMultipliers = true :=
  (eleven_seed_product_check_take_drop_at_2918 (n := 242)
    (eleven_seed_product_check_take_drop_at_2918 (n := 121)
      (by decide +kernel)
      (by decide +kernel))
    (eleven_seed_product_check_take_drop_at_2918 (n := 121)
      (by decide +kernel)
      (by decide +kernel)))

private theorem core_first_only_checked :
    elevenSeedProductListCheckAt2918 farSmallBinaryFirstOnlyMultipliers = true :=
  (eleven_seed_product_check_take_drop_at_2918 (n := 114)
    (by decide +kernel)
    (by decide +kernel))

private theorem core_second_only_checked :
    elevenSeedProductListCheckAt2918 farSmallBinarySecondOnlyMultipliers = true :=
  (eleven_seed_product_check_take_drop_at_2918 (n := 133)
    (by decide +kernel)
    (by decide +kernel))

private theorem core_list_check {b : ℕ} (_hb : b ∈ partners) :
    elevenSeedProductListCheckAt2918 (farSmallBinaryCoreMultiplierList b) = true := by
  unfold farSmallBinaryCoreMultiplierList elevenSeedProductListCheckAt2918
  rw [List.all_append]
  change (elevenSeedProductListCheckAt2918 farSmallBinaryCommonMultipliers && _) = true
  rw [core_common_checked]
  simp only [Bool.true_and]
  split
  · exact core_first_only_checked
  · exact core_second_only_checked

/-- The core-factor far successor shapes cannot divide the raw eleven seed. -/
theorem far_core_eleven_shape_not_dvd_at_2918 {b j M x : ℕ}
    (hb : b ∈ partners)
    (hM : M ∈ farSmallBinaryCoreMultiplierList b) (hj : j ≤ 42)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * 1459 ∣ x - 1) (hxEq : x = 2 * 11 ^ j * M - 1) :
    ¬ x ∣ 11 ^ 2918 + 1 := by
  exact result_of_eleven_seed_product_check_at_2918 (core_list_check hb) hM hj hxLo hxHi hxOrder hxEq

#print axioms far_core_eleven_shape_not_dvd_at_2918

private theorem check_two_take_drop {lefts : List ℕ} {n : ℕ}
    (hTake : elevenSeedProductListCheckAt2918 (twoExteriorProducts (lefts.take n)) = true)
    (hDrop : elevenSeedProductListCheckAt2918 (twoExteriorProducts (lefts.drop n)) = true) :
    elevenSeedProductListCheckAt2918 (twoExteriorProducts lefts) = true := by
  unfold elevenSeedProductListCheckAt2918 twoExteriorProducts at *
  rw [← List.take_append_drop n lefts, List.flatMap_append, List.all_append, hTake, hDrop]
  rfl

private theorem all_two_exterior_products_checked :
    elevenSeedProductListCheckAt2918 (twoExteriorProducts twoExteriorLeftFactors) = true :=
  check_two_take_drop (n := 4) (by decide +kernel)
    (check_two_take_drop (n := 5) (by decide +kernel)
      (check_two_take_drop (n := 6) (by decide +kernel)
        (check_two_take_drop (n := 7) (by decide +kernel)
          (check_two_take_drop (n := 11) (by decide +kernel) (by decide +kernel)))))

/-- The two-factor far successor shapes cannot divide the raw eleven seed. -/
theorem far_two_eleven_shape_not_dvd_at_2918 {d f j x : ℕ}
    (hd : d ∈ farNinePrimeList) (hf : f ∈ farNinePrimeList)
    (hNe : d ≠ f) (hj : j ≤ 4) (hProd : 2 * (d * f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * 1459 ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * f) - 1) :
    ¬ x ∣ 11 ^ 2918 + 1 := by
  have hM : d * f ∈ twoExteriorProducts twoExteriorLeftFactors := by
    rcases lt_or_gt_of_ne hNe with hLt | hGt
    · exact two_exterior_product_mem hd hf hLt hProd
    · rw [Nat.mul_comm d f] at hProd ⊢
      exact two_exterior_product_mem hf hd hGt hProd
  exact result_of_eleven_seed_product_check_at_2918 all_two_exterior_products_checked
    hM (hj.trans (by decide : 4 ≤ 42)) hxLo hxHi hxOrder hxEq

#print axioms far_two_eleven_shape_not_dvd_at_2918

end OMA.Erdos1052Z11ElevenSeedShapesAt2918
