import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part1
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part2
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part3
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part4
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part5
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part6
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part7
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part8
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part9
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part10
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part11
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part12
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part13
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part14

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

private theorem checked_near_core :
    (elevenSupportShapeProduct 42 (smallBinaryCoreMultiplierTree.toList)).Coprime (elevenSeedProductThrough 10179) := by
  simpa only [shape_coefficient_flatmap_singleton] using
    seed_shape_slice_coprime_full (parents := smallBinaryCoreMultiplierTree.toList) (expand := (fun x => [x]))
      (n := 1046) (by decide +kernel)
      (seed_shape_slice_coprime_append (start := 0) (n := 285) (m := 761)
      shape_product_eleven_through_10179_near_core_0
      shape_product_eleven_through_10179_near_core_285)

private theorem checked_near_two :
    (elevenSupportShapeProduct 4 (nearExtraShapeCoefficients)).Coprime (elevenSeedProductThrough 10179) := by
  simpa only [shape_coefficient_flatmap_singleton] using
    seed_shape_slice_coprime_full (parents := nearExtraShapeCoefficients) (expand := (fun x => [x]))
      (n := 21) (by decide +kernel)
      shape_product_eleven_through_10179_near_two_0

private theorem checked_near_one_0 :
    (elevenSupportShapeProduct 23 ((nearOneShapeParents 0).flatMap nearOneSeedProducts)).Coprime (elevenSeedProductThrough 10179) := by
  exact
    seed_shape_slice_coprime_full (parents := nearOneShapeParents 0) (expand := nearOneSeedProducts)
      (n := 893) (by decide +kernel)
      (seed_shape_slice_coprime_append (start := 0) (n := 246) (m := 647)
      (seed_shape_slice_coprime_append (start := 0) (n := 87) (m := 159)
        (seed_shape_slice_coprime_append (start := 0) (n := 36) (m := 51)
          (seed_shape_slice_coprime_append (start := 0) (n := 11) (m := 25)
            shape_product_eleven_through_10179_near_one_0_0
            (seed_shape_slice_coprime_append (start := 11) (n := 12) (m := 13)
              shape_product_eleven_through_10179_near_one_0_11
              shape_product_eleven_through_10179_near_one_0_23))
          (seed_shape_slice_coprime_append (start := 36) (n := 15) (m := 36)
            shape_product_eleven_through_10179_near_one_0_36
            (seed_shape_slice_coprime_append (start := 51) (n := 17) (m := 19)
              shape_product_eleven_through_10179_near_one_0_51
              shape_product_eleven_through_10179_near_one_0_68)))
        (seed_shape_slice_coprime_append (start := 87) (n := 68) (m := 91)
          (seed_shape_slice_coprime_append (start := 87) (n := 21) (m := 47)
            shape_product_eleven_through_10179_near_one_0_87
            (seed_shape_slice_coprime_append (start := 108) (n := 22) (m := 25)
              shape_product_eleven_through_10179_near_one_0_108
              shape_product_eleven_through_10179_near_one_0_130))
          (seed_shape_slice_coprime_append (start := 155) (n := 27) (m := 64)
            shape_product_eleven_through_10179_near_one_0_155
            (seed_shape_slice_coprime_append (start := 182) (n := 30) (m := 34)
              shape_product_eleven_through_10179_near_one_0_182
              shape_product_eleven_through_10179_near_one_0_212))))
      (seed_shape_slice_coprime_append (start := 246) (n := 267) (m := 380)
        (seed_shape_slice_coprime_append (start := 246) (n := 121) (m := 146)
          (seed_shape_slice_coprime_append (start := 246) (n := 37) (m := 84)
            shape_product_eleven_through_10179_near_one_0_246
            (seed_shape_slice_coprime_append (start := 283) (n := 41) (m := 43)
              shape_product_eleven_through_10179_near_one_0_283
              shape_product_eleven_through_10179_near_one_0_324))
          (seed_shape_slice_coprime_append (start := 367) (n := 47) (m := 99)
            shape_product_eleven_through_10179_near_one_0_367
            (seed_shape_slice_coprime_append (start := 414) (n := 49) (m := 50)
              shape_product_eleven_through_10179_near_one_0_414
              shape_product_eleven_through_10179_near_one_0_463)))
        (seed_shape_slice_coprime_append (start := 513) (n := 174) (m := 206)
          (seed_shape_slice_coprime_append (start := 513) (n := 55) (m := 119)
            shape_product_eleven_through_10179_near_one_0_513
            (seed_shape_slice_coprime_append (start := 568) (n := 59) (m := 60)
              shape_product_eleven_through_10179_near_one_0_568
              shape_product_eleven_through_10179_near_one_0_627))
          (seed_shape_slice_coprime_append (start := 687) (n := 132) (m := 74)
            (seed_shape_slice_coprime_append (start := 687) (n := 63) (m := 69)
              shape_product_eleven_through_10179_near_one_0_687
              shape_product_eleven_through_10179_near_one_0_750)
            (seed_shape_slice_coprime_append (start := 819) (n := 71) (m := 3)
              shape_product_eleven_through_10179_near_one_0_819
              shape_product_eleven_through_10179_near_one_0_890)))))

private theorem checked_near_one_1 :
    (elevenSupportShapeProduct 23 ((nearOneShapeParents 1).flatMap nearOneSeedProducts)).Coprime (elevenSeedProductThrough 10179) := by
  exact
    seed_shape_slice_coprime_full (parents := nearOneShapeParents 1) (expand := nearOneSeedProducts)
      (n := 894) (by decide +kernel)
      (seed_shape_slice_coprime_append (start := 0) (n := 413) (m := 481)
      (seed_shape_slice_coprime_append (start := 0) (n := 149) (m := 264)
        (seed_shape_slice_coprime_append (start := 0) (n := 72) (m := 77)
          shape_product_eleven_through_10179_near_one_1_0
          shape_product_eleven_through_10179_near_one_1_72)
        (seed_shape_slice_coprime_append (start := 149) (n := 87) (m := 177)
          shape_product_eleven_through_10179_near_one_1_149
          (seed_shape_slice_coprime_append (start := 236) (n := 88) (m := 89)
            shape_product_eleven_through_10179_near_one_1_236
            shape_product_eleven_through_10179_near_one_1_324)))
      (seed_shape_slice_coprime_append (start := 413) (n := 201) (m := 280)
        (seed_shape_slice_coprime_append (start := 413) (n := 96) (m := 105)
          shape_product_eleven_through_10179_near_one_1_413
          shape_product_eleven_through_10179_near_one_1_509)
        (seed_shape_slice_coprime_append (start := 614) (n := 111) (m := 169)
          shape_product_eleven_through_10179_near_one_1_614
          (seed_shape_slice_coprime_append (start := 725) (n := 111) (m := 58)
            shape_product_eleven_through_10179_near_one_1_725
            shape_product_eleven_through_10179_near_one_1_836))))

private theorem checked_near_one_2 :
    (elevenSupportShapeProduct 23 ((nearOneShapeParents 2).flatMap nearOneSeedProducts)).Coprime (elevenSeedProductThrough 10179) := by
  exact
    seed_shape_slice_coprime_full (parents := nearOneShapeParents 2) (expand := nearOneSeedProducts)
      (n := 894) (by decide +kernel)
      (seed_shape_slice_coprime_append (start := 0) (n := 425) (m := 469)
      (seed_shape_slice_coprime_append (start := 0) (n := 129) (m := 296)
        shape_product_eleven_through_10179_near_one_2_0
        (seed_shape_slice_coprime_append (start := 129) (n := 146) (m := 150)
          shape_product_eleven_through_10179_near_one_2_129
          shape_product_eleven_through_10179_near_one_2_275))
      (seed_shape_slice_coprime_append (start := 425) (n := 151) (m := 318)
        shape_product_eleven_through_10179_near_one_2_425
        (seed_shape_slice_coprime_append (start := 576) (n := 172) (m := 146)
          shape_product_eleven_through_10179_near_one_2_576
          shape_product_eleven_through_10179_near_one_2_748)))

private theorem checked_near_one_3 :
    (elevenSupportShapeProduct 23 ((nearOneShapeParents 3).flatMap nearOneSeedProducts)).Coprime (elevenSeedProductThrough 10179) := by
  exact
    seed_shape_slice_coprime_full (parents := nearOneShapeParents 3) (expand := nearOneSeedProducts)
      (n := 894) (by decide +kernel)
      (seed_shape_slice_coprime_append (start := 0) (n := 415) (m := 479)
      (seed_shape_slice_coprime_append (start := 0) (n := 206) (m := 209)
        shape_product_eleven_through_10179_near_one_3_0
        shape_product_eleven_through_10179_near_one_3_206)
      (seed_shape_slice_coprime_append (start := 415) (n := 253) (m := 226)
        shape_product_eleven_through_10179_near_one_3_415
        shape_product_eleven_through_10179_near_one_3_668))

private theorem checked_near_one_4 :
    (elevenSupportShapeProduct 23 ((nearOneShapeParents 4).flatMap nearOneSeedProducts)).Coprime (elevenSeedProductThrough 10179) := by
  exact
    seed_shape_slice_coprime_full (parents := nearOneShapeParents 4) (expand := nearOneSeedProducts)
      (n := 893) (by decide +kernel)
      (seed_shape_slice_coprime_append (start := 0) (n := 320) (m := 573)
      shape_product_eleven_through_10179_near_one_4_0
      (seed_shape_slice_coprime_append (start := 320) (n := 367) (m := 206)
        shape_product_eleven_through_10179_near_one_4_320
        shape_product_eleven_through_10179_near_one_4_687))

private theorem checked_near_one_5 :
    (elevenSupportShapeProduct 23 ((nearOneShapeParents 5).flatMap nearOneSeedProducts)).Coprime (elevenSeedProductThrough 10179) := by
  exact
    seed_shape_slice_coprime_full (parents := nearOneShapeParents 5) (expand := nearOneSeedProducts)
      (n := 894) (by decide +kernel)
      (seed_shape_slice_coprime_append (start := 0) (n := 523) (m := 371)
      shape_product_eleven_through_10179_near_one_5_0
      shape_product_eleven_through_10179_near_one_5_523)

private theorem checked_near_one_6 :
    (elevenSupportShapeProduct 23 ((nearOneShapeParents 6).flatMap nearOneSeedProducts)).Coprime (elevenSeedProductThrough 10179) := by
  exact
    seed_shape_slice_coprime_full (parents := nearOneShapeParents 6) (expand := nearOneSeedProducts)
      (n := 894) (by decide +kernel)
      (seed_shape_slice_coprime_append (start := 0) (n := 600) (m := 294)
      shape_product_eleven_through_10179_near_one_6_0
      shape_product_eleven_through_10179_near_one_6_600)

private theorem checked_near_one_7 :
    (elevenSupportShapeProduct 23 ((nearOneShapeParents 7).flatMap nearOneSeedProducts)).Coprime (elevenSeedProductThrough 10179) := by
  exact
    seed_shape_slice_coprime_full (parents := nearOneShapeParents 7) (expand := nearOneSeedProducts)
      (n := 894) (by decide +kernel)
      (seed_shape_slice_coprime_append (start := 0) (n := 619) (m := 275)
      shape_product_eleven_through_10179_near_one_7_0
      shape_product_eleven_through_10179_near_one_7_619)

theorem near_core_shapes_coprime_eleven_through_10179 :
    nearCoreShapeProduct.Coprime (elevenSeedProductThrough 10179) :=
  checked_near_core

theorem near_one_shapes_coprime_eleven_through_10179 {i : ℕ} (hi : i < 8) :
    (nearOneShapeProduct i).Coprime (elevenSeedProductThrough 10179) := by
  interval_cases i
  · exact checked_near_one_0
  · exact checked_near_one_1
  · exact checked_near_one_2
  · exact checked_near_one_3
  · exact checked_near_one_4
  · exact checked_near_one_5
  · exact checked_near_one_6
  · exact checked_near_one_7

theorem near_extra_two_shapes_coprime_eleven_through_10179 :
    nearExtraTwoShapeProduct.Coprime (elevenSeedProductThrough 10179) :=
  checked_near_two

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
