import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part13Slice1
import Erdos1052Z11FarShapeCoprimeBinaryThrough28406Part13Slice2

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

theorem shape_product_binary_through_28406_far_two_2304 :
    (seedShapeSliceProduct 4 (twoExteriorProducts twoExteriorLeftFactors) (fun x => [x]) 2304 2029).Coprime
      (OMA.Erdos1052Z11BinarySeedProductAtMostSixLarge.binarySeedProductAtMostSixLarge) :=
  seed_shape_slice_coprime_append (start := 2304) (n := 1014) (m := 1015)
    shape_product_binary_through_28406_far_two_2304_subslice1 shape_product_binary_through_28406_far_two_2304_subslice2

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
