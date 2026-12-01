import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part12Leaf1Slice1
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part12Leaf1Slice2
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

theorem shape_product_eleven_through_10179_near_one_3_415 :
    (seedShapeSliceProduct 23 (nearOneShapeParents 3) nearOneSeedProducts 415 253).Coprime
      (elevenSeedProductThrough 10179) :=
  (seed_shape_slice_coprime_append (start := 415) (n := 127) (m := 126)
    shape_product_eleven_through_10179_near_one_3_415_slice_1
    shape_product_eleven_through_10179_near_one_3_415_slice_2)

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
