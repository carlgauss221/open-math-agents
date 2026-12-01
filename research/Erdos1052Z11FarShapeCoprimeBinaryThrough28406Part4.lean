import Erdos1052Z11SeedShapeFamilies
import Erdos1052Z11BinarySeedProductAtMostSixLarge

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

theorem shape_product_binary_through_28406_far_one_52 :
    (seedShapeSliceProduct 23 (farNinePrimeList) oneExteriorProducts 52 17).Coprime
      (OMA.Erdos1052Z11BinarySeedProductAtMostSixLarge.binarySeedProductAtMostSixLarge) := by
  change Nat.gcd _ _ = 1
  rfl

theorem shape_product_binary_through_28406_far_one_69 :
    (seedShapeSliceProduct 23 (farNinePrimeList) oneExteriorProducts 69 19).Coprime
      (OMA.Erdos1052Z11BinarySeedProductAtMostSixLarge.binarySeedProductAtMostSixLarge) := by
  change Nat.gcd _ _ = 1
  rfl

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
