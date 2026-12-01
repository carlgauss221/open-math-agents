import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part3Batch2Batch2Slice1
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part3Batch2Batch2Slice2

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

theorem shape_product_eleven_through_10179_far_one_155 :
    (seedShapeSliceProduct 23 (farNinePrimeList) oneExteriorProducts 155 27).Coprime
      (elevenSeedProductThrough 10179) :=
  seed_shape_slice_coprime_append (start := 155) (n := 13) (m := 14)
    shape_product_eleven_through_10179_far_one_155_subslice1 shape_product_eleven_through_10179_far_one_155_subslice2

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
