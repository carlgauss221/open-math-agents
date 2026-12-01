import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part3Leaf4Slice1
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part3Leaf4Slice2
import Erdos1052Z11SeedShapeFamilies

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

theorem shape_product_eleven_through_10179_near_one_0_155 :
    (seedShapeSliceProduct 23 (nearOneShapeParents 0) nearOneSeedProducts 155 27).Coprime
      (elevenSeedProductThrough 10179) :=
  (seed_shape_slice_coprime_append (start := 155) (n := 14) (m := 13)
    shape_product_eleven_through_10179_near_one_0_155_slice_1
    shape_product_eleven_through_10179_near_one_0_155_slice_2)

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
