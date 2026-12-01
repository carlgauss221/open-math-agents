import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part1
import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part2
import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part3
import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part4
import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part5
import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part6
import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part7
import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part8
import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part9
import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part10
import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part11
import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part12
import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part13

namespace OMA.Erdos1052Z11ElevenSeedShapesThrough10179

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorProducts)
open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks (twoExteriorProducts twoExteriorLeftFactors)
open OMA.Erdos1052Z11NearSmallBinaryCoreOrderChecks (smallBinaryCoreMultiplierTree)
open OMA.Erdos1052Z11NearOneSeedShapeThrough1726 (nearOneSeedProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 45000

private theorem checked_far_core_common :
    (elevenSupportShapeProduct 42 (farSmallBinaryCommonMultipliers)).Coprime (OMA.Erdos1052Z11BinarySeedProductAtMostSixLarge.binarySeedProductAtMostSixLarge) := by
  simpa only [shape_coefficient_flatmap_singleton] using
    seed_shape_slice_coprime_full (parents := farSmallBinaryCommonMultipliers) (expand := (fun x => [x]))
      (n := 484) (by decide +kernel)
      shape_product_binary_through_28406_far_core_common_0

private theorem checked_far_core_first :
    (elevenSupportShapeProduct 42 (farSmallBinaryFirstOnlyMultipliers)).Coprime (OMA.Erdos1052Z11BinarySeedProductAtMostSixLarge.binarySeedProductAtMostSixLarge) := by
  simpa only [shape_coefficient_flatmap_singleton] using
    seed_shape_slice_coprime_full (parents := farSmallBinaryFirstOnlyMultipliers) (expand := (fun x => [x]))
      (n := 228) (by decide +kernel)
      shape_product_binary_through_28406_far_core_first_0

private theorem checked_far_core_second :
    (elevenSupportShapeProduct 42 (farSmallBinarySecondOnlyMultipliers)).Coprime (OMA.Erdos1052Z11BinarySeedProductAtMostSixLarge.binarySeedProductAtMostSixLarge) := by
  simpa only [shape_coefficient_flatmap_singleton] using
    seed_shape_slice_coprime_full (parents := farSmallBinarySecondOnlyMultipliers) (expand := (fun x => [x]))
      (n := 265) (by decide +kernel)
      shape_product_binary_through_28406_far_core_second_0

private theorem checked_far_one :
    (elevenSupportShapeProduct 23 ((farNinePrimeList).flatMap oneExteriorProducts)).Coprime (OMA.Erdos1052Z11BinarySeedProductAtMostSixLarge.binarySeedProductAtMostSixLarge) := by
  exact
    seed_shape_slice_coprime_full (parents := farNinePrimeList) (expand := oneExteriorProducts)
      (n := 737) (by decide +kernel)
      (seed_shape_slice_coprime_append (start := 0) (n := 218) (m := 519)
      (seed_shape_slice_coprime_append (start := 0) (n := 69) (m := 149)
        (seed_shape_slice_coprime_append (start := 0) (n := 23) (m := 46)
          (seed_shape_slice_coprime_append (start := 0) (n := 11) (m := 12)
            shape_product_binary_through_28406_far_one_0
            shape_product_binary_through_28406_far_one_11)
          (seed_shape_slice_coprime_append (start := 23) (n := 14) (m := 32)
            shape_product_binary_through_28406_far_one_23
            (seed_shape_slice_coprime_append (start := 37) (n := 15) (m := 17)
              shape_product_binary_through_28406_far_one_37
              shape_product_binary_through_28406_far_one_52)))
        (seed_shape_slice_coprime_append (start := 69) (n := 63) (m := 86)
          (seed_shape_slice_coprime_append (start := 69) (n := 19) (m := 44)
            shape_product_binary_through_28406_far_one_69
            (seed_shape_slice_coprime_append (start := 88) (n := 21) (m := 23)
              shape_product_binary_through_28406_far_one_88
              shape_product_binary_through_28406_far_one_109))
          (seed_shape_slice_coprime_append (start := 132) (n := 26) (m := 60)
            shape_product_binary_through_28406_far_one_132
            (seed_shape_slice_coprime_append (start := 158) (n := 28) (m := 32)
              shape_product_binary_through_28406_far_one_158
              shape_product_binary_through_28406_far_one_186))))
      (seed_shape_slice_coprime_append (start := 218) (n := 212) (m := 307)
        (seed_shape_slice_coprime_append (start := 218) (n := 74) (m := 138)
          (seed_shape_slice_coprime_append (start := 218) (n := 35) (m := 39)
            shape_product_binary_through_28406_far_one_218
            shape_product_binary_through_28406_far_one_253)
          (seed_shape_slice_coprime_append (start := 292) (n := 43) (m := 95)
            shape_product_binary_through_28406_far_one_292
            (seed_shape_slice_coprime_append (start := 335) (n := 45) (m := 50)
              shape_product_binary_through_28406_far_one_335
              shape_product_binary_through_28406_far_one_380)))
        (seed_shape_slice_coprime_append (start := 430) (n := 163) (m := 144)
          (seed_shape_slice_coprime_append (start := 430) (n := 51) (m := 112)
            shape_product_binary_through_28406_far_one_430
            (seed_shape_slice_coprime_append (start := 481) (n := 53) (m := 59)
              shape_product_binary_through_28406_far_one_481
              shape_product_binary_through_28406_far_one_534))
          (seed_shape_slice_coprime_append (start := 593) (n := 61) (m := 83)
            shape_product_binary_through_28406_far_one_593
            (seed_shape_slice_coprime_append (start := 654) (n := 63) (m := 20)
              shape_product_binary_through_28406_far_one_654
              shape_product_binary_through_28406_far_one_717)))))

private theorem checked_far_two :
    (elevenSupportShapeProduct 4 (twoExteriorProducts twoExteriorLeftFactors)).Coprime (OMA.Erdos1052Z11BinarySeedProductAtMostSixLarge.binarySeedProductAtMostSixLarge) := by
  simpa only [shape_coefficient_flatmap_singleton] using
    seed_shape_slice_coprime_full (parents := twoExteriorProducts twoExteriorLeftFactors) (expand := (fun x => [x]))
      (n := 4333) (by decide +kernel)
      (seed_shape_slice_coprime_append (start := 0) (n := 2304) (m := 2029)
      shape_product_binary_through_28406_far_two_0
      shape_product_binary_through_28406_far_two_2304)

theorem far_core_shapes_coprime_binary_through_28406 {b : ℕ} (_hb : b ∈ partners) :
    (farCoreShapeProduct b).Coprime (OMA.Erdos1052Z11BinarySeedProductAtMostSixLarge.binarySeedProductAtMostSixLarge) := by
  rw [farCoreShapeProduct, farSmallBinaryCoreMultiplierList, support_shape_product_append]
  apply checked_far_core_common.mul_left
  split
  · exact checked_far_core_first
  · exact checked_far_core_second

theorem far_one_shapes_coprime_binary_through_28406 :
    farOneShapeProduct.Coprime (OMA.Erdos1052Z11BinarySeedProductAtMostSixLarge.binarySeedProductAtMostSixLarge) :=
  checked_far_one

theorem far_two_shapes_coprime_binary_through_28406 :
    farTwoShapeProduct.Coprime (OMA.Erdos1052Z11BinarySeedProductAtMostSixLarge.binarySeedProductAtMostSixLarge) :=
  checked_far_two

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
