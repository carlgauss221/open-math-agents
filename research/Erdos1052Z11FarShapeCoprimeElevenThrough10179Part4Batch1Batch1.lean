import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part4Batch1Batch1Slice1
import Erdos1052Z11FarShapeCoprimeElevenThrough10179Part4Batch1Batch1Slice2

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

theorem shape_product_eleven_through_10179_far_one_182 :
    (seedShapeSliceProduct 23 (farNinePrimeList) oneExteriorProducts 182 31).Coprime
      (elevenSeedProductThrough 10179) :=
  seed_shape_slice_coprime_append (start := 182) (n := 15) (m := 16)
    shape_product_eleven_through_10179_far_one_182_subslice1 shape_product_eleven_through_10179_far_one_182_subslice2

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
