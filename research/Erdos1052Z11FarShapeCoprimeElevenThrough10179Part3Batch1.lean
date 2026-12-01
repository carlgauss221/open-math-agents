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

theorem shape_product_eleven_through_10179_far_one_87 :
    (seedShapeSliceProduct 23 (farNinePrimeList) oneExteriorProducts 87 21).Coprime
      (elevenSeedProductThrough 10179) := by
  change Nat.gcd _ _ = 1
  rfl

theorem shape_product_eleven_through_10179_far_one_108 :
    (seedShapeSliceProduct 23 (farNinePrimeList) oneExteriorProducts 108 22).Coprime
      (elevenSeedProductThrough 10179) := by
  change Nat.gcd _ _ = 1
  rfl

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
