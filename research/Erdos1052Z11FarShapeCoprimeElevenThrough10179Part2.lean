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

theorem shape_product_eleven_through_10179_far_one_23 :
    (seedShapeSliceProduct 23 (farNinePrimeList) oneExteriorProducts 23 13).Coprime
      (elevenSeedProductThrough 10179) := by
  change Nat.gcd _ _ = 1
  rfl

theorem shape_product_eleven_through_10179_far_one_36 :
    (seedShapeSliceProduct 23 (farNinePrimeList) oneExteriorProducts 36 15).Coprime
      (elevenSeedProductThrough 10179) := by
  change Nat.gcd _ _ = 1
  rfl

theorem shape_product_eleven_through_10179_far_one_51 :
    (seedShapeSliceProduct 23 (farNinePrimeList) oneExteriorProducts 51 17).Coprime
      (elevenSeedProductThrough 10179) := by
  change Nat.gcd _ _ = 1
  rfl

theorem shape_product_eleven_through_10179_far_one_68 :
    (seedShapeSliceProduct 23 (farNinePrimeList) oneExteriorProducts 68 19).Coprime
      (elevenSeedProductThrough 10179) := by
  change Nat.gcd _ _ = 1
  rfl

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
