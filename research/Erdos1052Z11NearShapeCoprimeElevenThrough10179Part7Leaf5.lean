import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part7Leaf5Slice1
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part7Leaf5Slice2
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part7Leaf5Slice3
import Erdos1052Z11NearShapeCoprimeElevenThrough10179Part7Leaf5Slice4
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

theorem shape_product_eleven_through_10179_near_one_1_72 :
    (seedShapeSliceProduct 23 (nearOneShapeParents 1) nearOneSeedProducts 72 77).Coprime
      (elevenSeedProductThrough 10179) :=
  (seed_shape_slice_coprime_append (start := 72) (n := 39) (m := 38)
    (seed_shape_slice_coprime_append (start := 72) (n := 20) (m := 19)
    shape_product_eleven_through_10179_near_one_1_72_slice_1
    shape_product_eleven_through_10179_near_one_1_72_slice_2)
    (seed_shape_slice_coprime_append (start := 111) (n := 19) (m := 19)
    shape_product_eleven_through_10179_near_one_1_72_slice_3
    shape_product_eleven_through_10179_near_one_1_72_slice_4))

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
