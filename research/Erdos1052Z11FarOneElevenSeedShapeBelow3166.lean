import Erdos1052Z11FarOneElevenSeedShapeBelow3166Part1
import Erdos1052Z11FarOneElevenSeedShapeBelow3166Part2
import Erdos1052Z11FarOneElevenSeedShapeBelow3166Part3
import Erdos1052Z11FarOneElevenSeedShapeBelow3166Part4

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3166

open OMA.Erdos1052Z11SeedIndexDataBelow3166 (elevenHalvesBelow3166)

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks
  (oneExteriorParentBlocks flatten_oneExteriorParentBlocks length_oneExteriorParentBlocks
    mem_oneExteriorProducts)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem far_one_seed_parent_check_below_3166 {i : ℕ} (hi : i < oneExteriorParentBlocks.length) :
    farOneSeedParentBlockCheckBelow3166 oneExteriorParentBlocks[i]! = true := by
  rw [length_oneExteriorParentBlocks] at hi
  by_cases h4 : i < 4
  · exact far_one_seed_blocks_below_3166_part_1 (Nat.zero_le i) h4
  by_cases h8 : i < 8
  · exact far_one_seed_blocks_below_3166_part_2 (Nat.le_of_not_gt h4) h8
  by_cases h12 : i < 12
  · exact far_one_seed_blocks_below_3166_part_3 (Nat.le_of_not_gt h8) h12
  by_cases h16 : i < 16
  · exact far_one_seed_blocks_below_3166_part_4 (Nat.le_of_not_gt h12) h16
  by_cases h20 : i < 20
  · exact far_one_seed_blocks_below_3166_part_5 (Nat.le_of_not_gt h16) h20
  by_cases h24 : i < 24
  · exact far_one_seed_blocks_below_3166_part_6 (Nat.le_of_not_gt h20) h24
  by_cases h28 : i < 28
  · exact far_one_seed_blocks_below_3166_part_7 (Nat.le_of_not_gt h24) h28
  exact far_one_seed_blocks_below_3166_part_8 (Nat.le_of_not_gt h28) hi

/-- The one-factor far successor shapes cannot divide the raw eleven seed. -/
theorem far_one_eleven_shape_not_dvd_below_3166 {t d M j x : ℕ}
    (hIndex : t ∈ elevenHalvesBelow3166)
    (hd : d ∈ farNinePrimeList)
    (hM : M ∈ farTwoFreeMultiplierList) (hj : j ≤ 23)
    (hProd : 2 * (d * M) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * M) - 1) :
    ¬ x ∣ 11 ^ (2 * t) + 1 := by
  have hdFlat : d ∈ oneExteriorParentBlocks.flatten := by
    rw [flatten_oneExteriorParentBlocks]
    exact hd
  obtain ⟨block, hBlock, hdBlock⟩ := List.mem_flatten.mp hdFlat
  obtain ⟨i, hi, hBlockEq⟩ := List.mem_iff_getElem.mp hBlock
  have hCheck : farOneSeedParentBlockCheckBelow3166 block = true := by
    simpa only [getElem!_pos oneExteriorParentBlocks i hi, hBlockEq] using far_one_seed_parent_check_below_3166 hi
  have hListCheck := List.all_eq_true.mp hCheck d hdBlock
  exact result_of_eleven_seed_product_check_below_3166 hListCheck hIndex (mem_oneExteriorProducts hM hProd)
    (hj.trans (by decide : 23 ≤ 42)) hxLo hxHi hxOrder hxEq

#print axioms far_one_eleven_shape_not_dvd_below_3166

end OMA.Erdos1052Z11ElevenSeedShapesBelow3166
