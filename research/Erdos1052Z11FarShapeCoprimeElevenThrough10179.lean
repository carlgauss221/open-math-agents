import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part1
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part2
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part3Batch1
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part3Batch2Batch1
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part3Batch2Batch2
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part4Batch1Batch1
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part4Batch1Batch2
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part4Batch2Batch1
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part4Batch2Batch2
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part5Batch1Batch1
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part5Batch1Batch2
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part5Batch2Batch1
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part5Batch2Batch2
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part6Batch1Batch1
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part6Batch1Batch2
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part6Batch2Batch1
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part6Batch2Batch2
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part7Batch1
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part7Batch2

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
    (elevenSupportShapeProduct 42 (farSmallBinaryCommonMultipliers)).Coprime (elevenSeedProductThrough 10179) := by
  simpa only [shape_coefficient_flatmap_singleton] using
    seed_shape_slice_coprime_full (parents := farSmallBinaryCommonMultipliers) (expand := (fun x => [x]))
      (n := 484) (by decide +kernel)
      shape_product_eleven_through_10179_far_core_common_0

private theorem checked_far_core_first :
    (elevenSupportShapeProduct 42 (farSmallBinaryFirstOnlyMultipliers)).Coprime (elevenSeedProductThrough 10179) := by
  simpa only [shape_coefficient_flatmap_singleton] using
    seed_shape_slice_coprime_full (parents := farSmallBinaryFirstOnlyMultipliers) (expand := (fun x => [x]))
      (n := 228) (by decide +kernel)
      shape_product_eleven_through_10179_far_core_first_0

private theorem checked_far_core_second :
    (elevenSupportShapeProduct 42 (farSmallBinarySecondOnlyMultipliers)).Coprime (elevenSeedProductThrough 10179) := by
  simpa only [shape_coefficient_flatmap_singleton] using
    seed_shape_slice_coprime_full (parents := farSmallBinarySecondOnlyMultipliers) (expand := (fun x => [x]))
      (n := 265) (by decide +kernel)
      shape_product_eleven_through_10179_far_core_second_0

private theorem checked_far_one :
    (elevenSupportShapeProduct 23 ((farNinePrimeList).flatMap oneExteriorProducts)).Coprime (elevenSeedProductThrough 10179) := by
  exact
    seed_shape_slice_coprime_full (parents := farNinePrimeList) (expand := oneExteriorProducts)
      (n := 737) (by decide +kernel)
      (seed_shape_slice_coprime_append (start := 0) (n := 213) (m := 524)
      (seed_shape_slice_coprime_append (start := 0) (n := 68) (m := 145)
        (seed_shape_slice_coprime_append (start := 0) (n := 23) (m := 45)
          (seed_shape_slice_coprime_append (start := 0) (n := 11) (m := 12)
            shape_product_eleven_through_10179_far_one_0
            shape_product_eleven_through_10179_far_one_11)
          (seed_shape_slice_coprime_append (start := 23) (n := 13) (m := 32)
            shape_product_eleven_through_10179_far_one_23
            (seed_shape_slice_coprime_append (start := 36) (n := 15) (m := 17)
              shape_product_eleven_through_10179_far_one_36
              shape_product_eleven_through_10179_far_one_51)))
        (seed_shape_slice_coprime_append (start := 68) (n := 62) (m := 83)
          (seed_shape_slice_coprime_append (start := 68) (n := 19) (m := 43)
            shape_product_eleven_through_10179_far_one_68
            (seed_shape_slice_coprime_append (start := 87) (n := 21) (m := 22)
              shape_product_eleven_through_10179_far_one_87
              shape_product_eleven_through_10179_far_one_108))
          (seed_shape_slice_coprime_append (start := 130) (n := 25) (m := 58)
            shape_product_eleven_through_10179_far_one_130
            (seed_shape_slice_coprime_append (start := 155) (n := 27) (m := 31)
              shape_product_eleven_through_10179_far_one_155
              shape_product_eleven_through_10179_far_one_182))))
      (seed_shape_slice_coprime_append (start := 213) (n := 205) (m := 319)
        (seed_shape_slice_coprime_append (start := 213) (n := 72) (m := 133)
          (seed_shape_slice_coprime_append (start := 213) (n := 34) (m := 38)
            shape_product_eleven_through_10179_far_one_213
            shape_product_eleven_through_10179_far_one_247)
          (seed_shape_slice_coprime_append (start := 285) (n := 41) (m := 92)
            shape_product_eleven_through_10179_far_one_285
            (seed_shape_slice_coprime_append (start := 326) (n := 44) (m := 48)
              shape_product_eleven_through_10179_far_one_326
              shape_product_eleven_through_10179_far_one_370)))
        (seed_shape_slice_coprime_append (start := 418) (n := 157) (m := 162)
          (seed_shape_slice_coprime_append (start := 418) (n := 50) (m := 107)
            shape_product_eleven_through_10179_far_one_418
            (seed_shape_slice_coprime_append (start := 468) (n := 51) (m := 56)
              shape_product_eleven_through_10179_far_one_468
              shape_product_eleven_through_10179_far_one_519))
          (seed_shape_slice_coprime_append (start := 575) (n := 59) (m := 103)
            shape_product_eleven_through_10179_far_one_575
            (seed_shape_slice_coprime_append (start := 634) (n := 60) (m := 43)
              shape_product_eleven_through_10179_far_one_634
              shape_product_eleven_through_10179_far_one_694)))))

private theorem checked_far_two :
    (elevenSupportShapeProduct 4 (twoExteriorProducts twoExteriorLeftFactors)).Coprime (elevenSeedProductThrough 10179) := by
  simpa only [shape_coefficient_flatmap_singleton] using
    seed_shape_slice_coprime_full (parents := twoExteriorProducts twoExteriorLeftFactors) (expand := (fun x => [x]))
      (n := 4333) (by decide +kernel)
      (seed_shape_slice_coprime_append (start := 0) (n := 2252) (m := 2081)
      shape_product_eleven_through_10179_far_two_0
      shape_product_eleven_through_10179_far_two_2252)

theorem far_core_shapes_coprime_eleven_through_10179 {b : ℕ} (_hb : b ∈ partners) :
    (farCoreShapeProduct b).Coprime (elevenSeedProductThrough 10179) := by
  rw [farCoreShapeProduct, farSmallBinaryCoreMultiplierList, support_shape_product_append]
  apply checked_far_core_common.mul_left
  split
  · exact checked_far_core_first
  · exact checked_far_core_second

theorem far_one_shapes_coprime_eleven_through_10179 :
    farOneShapeProduct.Coprime (elevenSeedProductThrough 10179) :=
  checked_far_one

theorem far_two_shapes_coprime_eleven_through_10179 :
    farTwoShapeProduct.Coprime (elevenSeedProductThrough 10179) :=
  checked_far_two

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
