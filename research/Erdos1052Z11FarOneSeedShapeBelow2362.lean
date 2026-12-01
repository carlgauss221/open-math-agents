import Erdos1052Z11FarOneSeedShapeThrough1726
import Erdos1052Z11FarOneSeedShapeBelow2362Part1
import Erdos1052Z11FarOneSeedShapeBelow2362Part2
import Erdos1052Z11FarOneSeedShapeBelow2362Part3
import Erdos1052Z11FarOneSeedShapeBelow2362Part4
import Erdos1052Z11FarOneSeedShapeBelow2362Part5
import Erdos1052Z11FarOneSeedShapeBelow2362Part6
import Erdos1052Z11FarOneSeedShapeBelow2362Part7
import Erdos1052Z11FarOneSeedShapeBelow2362Part8

namespace OMA.Erdos1052Z11FarOneSeedShapeBelow2362

open OMA.Erdos1052Z11FarOneSeedShapeThrough1726 (far_one_seed_shape_not_dvd_through_1726)
open OMA.Erdos1052Z11SeedProductOrderBelow2362 (seed_index_mem_split)

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11SeedProductOrderBelow2362
  (seedIndicesBelow2362 result_of_seed_product_list_check)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks
  (oneExteriorParentBlocks flatten_oneExteriorParentBlocks length_oneExteriorParentBlocks
    mem_oneExteriorProducts)

private theorem one_seed_parent_check {i : ℕ} (hi : i < oneExteriorParentBlocks.length) :
    oneSeedParentBlockCheck oneExteriorParentBlocks[i]! = true := by
  rw [length_oneExteriorParentBlocks] at hi
  by_cases h4 : i < 4
  · exact one_seed_parent_blocks_1 (Nat.zero_le i) h4
  by_cases h8 : i < 8
  · exact one_seed_parent_blocks_2 (Nat.le_of_not_gt h4) h8
  by_cases h12 : i < 12
  · exact one_seed_parent_blocks_3 (Nat.le_of_not_gt h8) h12
  by_cases h16 : i < 16
  · exact one_seed_parent_blocks_4 (Nat.le_of_not_gt h12) h16
  by_cases h20 : i < 20
  · exact one_seed_parent_blocks_5 (Nat.le_of_not_gt h16) h20
  by_cases h24 : i < 24
  · exact one_seed_parent_blocks_6 (Nat.le_of_not_gt h20) h24
  by_cases h28 : i < 28
  · exact one_seed_parent_blocks_7 (Nat.le_of_not_gt h24) h28
  exact one_seed_parent_blocks_8 (Nat.le_of_not_gt h28) hi

/-- The one-factor successor shapes exclude divisibility of all seed rows below the cutoff. -/
theorem far_one_seed_shape_not_dvd_below_2362 {a t d M j x : ℕ}
    (hIdx : (a, t) ∈ seedIndicesBelow2362) (hd : d ∈ farNinePrimeList)
    (hM : M ∈ farTwoFreeMultiplierList) (hj : j ≤ 23)
    (hProd : 2 * (d * M) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * M) - 1) :
    ¬ x ∣ a ^ (2 * t) + 1 := by
  rcases seed_index_mem_split hIdx with hOld | hNew
  · exact far_one_seed_shape_not_dvd_through_1726 hOld hd hM hj hProd hxLo hxHi hxOrder hxEq
  · have hdFlat : d ∈ oneExteriorParentBlocks.flatten := by
      rw [flatten_oneExteriorParentBlocks]
      exact hd
    obtain ⟨block, hBlock, hdBlock⟩ := List.mem_flatten.mp hdFlat
    obtain ⟨i, hi, hBlockEq⟩ := List.mem_iff_getElem.mp hBlock
    have hCheck : oneSeedParentBlockCheck block = true := by
      simpa only [getElem!_pos oneExteriorParentBlocks i hi, hBlockEq] using one_seed_parent_check hi
    have hListCheck := List.all_eq_true.mp hCheck d hdBlock
    exact result_of_seed_product_list_check hListCheck hNew (mem_oneExteriorProducts hM hProd)
      (hj.trans (by decide : 23 ≤ 42)) hxLo hxHi hxOrder hxEq

#print axioms far_one_seed_shape_not_dvd_below_2362

end OMA.Erdos1052Z11FarOneSeedShapeBelow2362
