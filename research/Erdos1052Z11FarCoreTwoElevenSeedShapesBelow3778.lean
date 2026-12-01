import Erdos1052Z11ElevenSeedProductOrderBelow3778
import Erdos1052Z11DivisorsAfterSmallestPairsCore41
import Erdos1052Z11FarSmallBinaryMultiplierData
import Erdos1052Z11FarSmallBinaryTwoExteriorArithmetic

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3778

open OMA.Erdos1052Z11SeedIndexDataBelow3778 (elevenHalvesBelow3778)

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
    elevenSeedProductListCheckBelow3778 farSmallBinaryCommonMultipliers = true :=
  (eleven_seed_product_check_take_drop_below_3778 (n := 242)
    (eleven_seed_product_check_take_drop_below_3778 (n := 121)
      (by decide +kernel)
      (by decide +kernel))
    (eleven_seed_product_check_take_drop_below_3778 (n := 121)
      (by decide +kernel)
      (by decide +kernel)))

private theorem core_first_only_checked :
    elevenSeedProductListCheckBelow3778 farSmallBinaryFirstOnlyMultipliers = true :=
  (eleven_seed_product_check_take_drop_below_3778 (n := 114)
    (by decide +kernel)
    (by decide +kernel))

private theorem core_second_only_checked :
    elevenSeedProductListCheckBelow3778 farSmallBinarySecondOnlyMultipliers = true :=
  (eleven_seed_product_check_take_drop_below_3778 (n := 133)
    (by decide +kernel)
    (by decide +kernel))

private theorem core_list_check {b : ℕ} (_hb : b ∈ partners) :
    elevenSeedProductListCheckBelow3778 (farSmallBinaryCoreMultiplierList b) = true := by
  unfold farSmallBinaryCoreMultiplierList elevenSeedProductListCheckBelow3778
  rw [List.all_append]
  change (elevenSeedProductListCheckBelow3778 farSmallBinaryCommonMultipliers && _) = true
  rw [core_common_checked]
  simp only [Bool.true_and]
  split
  · exact core_first_only_checked
  · exact core_second_only_checked

/-- The core-factor far successor shapes cannot divide the raw eleven seed. -/
theorem far_core_eleven_shape_not_dvd_below_3778 {t b j M x : ℕ}
    (hIndex : t ∈ elevenHalvesBelow3778)
    (hb : b ∈ partners)
    (hM : M ∈ farSmallBinaryCoreMultiplierList b) (hj : j ≤ 42)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * M - 1) :
    ¬ x ∣ 11 ^ (2 * t) + 1 := by
  exact result_of_eleven_seed_product_check_below_3778 (core_list_check hb) hIndex hM hj hxLo hxHi hxOrder hxEq

#print axioms far_core_eleven_shape_not_dvd_below_3778

private theorem check_two_take_drop {lefts : List ℕ} {n : ℕ}
    (hTake : elevenSeedProductListCheckBelow3778 (twoExteriorProducts (lefts.take n)) = true)
    (hDrop : elevenSeedProductListCheckBelow3778 (twoExteriorProducts (lefts.drop n)) = true) :
    elevenSeedProductListCheckBelow3778 (twoExteriorProducts lefts) = true := by
  unfold elevenSeedProductListCheckBelow3778 twoExteriorProducts at *
  rw [← List.take_append_drop n lefts, List.flatMap_append, List.all_append, hTake, hDrop]
  rfl

private theorem all_two_exterior_products_checked :
    elevenSeedProductListCheckBelow3778 (twoExteriorProducts twoExteriorLeftFactors) = true :=
  check_two_take_drop (n := 4) (by decide +kernel)
    (check_two_take_drop (n := 5) (by decide +kernel)
      (check_two_take_drop (n := 6) (by decide +kernel)
        (check_two_take_drop (n := 7) (by decide +kernel)
          (check_two_take_drop (n := 11) (by decide +kernel) (by decide +kernel)))))

/-- The two-factor far successor shapes cannot divide the raw eleven seed. -/
theorem far_two_eleven_shape_not_dvd_below_3778 {t d f j x : ℕ}
    (hIndex : t ∈ elevenHalvesBelow3778)
    (hd : d ∈ farNinePrimeList) (hf : f ∈ farNinePrimeList)
    (hNe : d ≠ f) (hj : j ≤ 4) (hProd : 2 * (d * f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * f) - 1) :
    ¬ x ∣ 11 ^ (2 * t) + 1 := by
  have hM : d * f ∈ twoExteriorProducts twoExteriorLeftFactors := by
    rcases lt_or_gt_of_ne hNe with hLt | hGt
    · exact two_exterior_product_mem hd hf hLt hProd
    · rw [Nat.mul_comm d f] at hProd ⊢
      exact two_exterior_product_mem hf hd hGt hProd
  exact result_of_eleven_seed_product_check_below_3778 all_two_exterior_products_checked
    hIndex hM (hj.trans (by decide : 4 ≤ 42)) hxLo hxHi hxOrder hxEq

#print axioms far_two_eleven_shape_not_dvd_below_3778

end OMA.Erdos1052Z11ElevenSeedShapesBelow3778
