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

theorem shape_product_eleven_through_10179_far_core_common_0 :
    (seedShapeSliceProduct 42 (farSmallBinaryCommonMultipliers) (fun x => [x]) 0 484).Coprime
      (elevenSeedProductThrough 10179) := by
  change Nat.gcd _ _ = 1
  rfl

theorem shape_product_eleven_through_10179_far_core_first_0 :
    (seedShapeSliceProduct 42 (farSmallBinaryFirstOnlyMultipliers) (fun x => [x]) 0 228).Coprime
      (elevenSeedProductThrough 10179) := by
  change Nat.gcd _ _ = 1
  rfl

theorem shape_product_eleven_through_10179_far_core_second_0 :
    (seedShapeSliceProduct 42 (farSmallBinarySecondOnlyMultipliers) (fun x => [x]) 0 265).Coprime
      (elevenSeedProductThrough 10179) := by
  change Nat.gcd _ _ = 1
  rfl

theorem shape_product_eleven_through_10179_far_one_0 :
    (seedShapeSliceProduct 23 (farNinePrimeList) oneExteriorProducts 0 11).Coprime
      (elevenSeedProductThrough 10179) := by
  change Nat.gcd _ _ = 1
  rfl

theorem shape_product_eleven_through_10179_far_one_11 :
    (seedShapeSliceProduct 23 (farNinePrimeList) oneExteriorProducts 11 12).Coprime
      (elevenSeedProductThrough 10179) := by
  change Nat.gcd _ _ = 1
  rfl

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
