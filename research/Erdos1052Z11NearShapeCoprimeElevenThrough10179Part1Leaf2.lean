import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part1Leaf2Slice1
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part1Leaf2Slice2
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part1Leaf2Slice3
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part1Leaf2Slice4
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

theorem shape_product_eleven_through_10179_near_core_285 :
    (seedShapeSliceProduct 42 (smallBinaryCoreMultiplierTree.toList) (fun x => [x]) 285 761).Coprime
      (elevenSeedProductThrough 10179) :=
  (seed_shape_slice_coprime_append (start := 285) (n := 381) (m := 380)
    (seed_shape_slice_coprime_append (start := 285) (n := 191) (m := 190)
    shape_product_eleven_through_10179_near_core_285_slice_1
    shape_product_eleven_through_10179_near_core_285_slice_2)
    (seed_shape_slice_coprime_append (start := 666) (n := 190) (m := 190)
    shape_product_eleven_through_10179_near_core_285_slice_3
    shape_product_eleven_through_10179_near_core_285_slice_4))

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
