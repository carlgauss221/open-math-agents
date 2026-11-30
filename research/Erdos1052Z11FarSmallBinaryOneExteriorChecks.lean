import Erdos1052Z11FarSmallBinaryOneExteriorPart1
import Erdos1052Z11FarSmallBinaryOneExteriorPart2
import Erdos1052Z11FarSmallBinaryOneExteriorPart3
import Erdos1052Z11FarSmallBinaryOneExteriorPart4

namespace OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarTwoBinaryIndexCatalogs (farSingleSophieTwoBinaryIndexList)
open OMA.Erdos1052Z11FarSmallBinaryCoreOrderArithmetic (result_of_small_core_list_check)

private theorem one_exterior_checks {i : ℕ} (hi : i < oneExteriorParentBlocks.length) :
    oneExteriorParentsCheck oneExteriorParentBlocks[i]! = true := by
  rw [length_oneExteriorParentBlocks] at hi
  by_cases h8 : i < 8
  · exact one_exterior_blocks_1 (Nat.zero_le i) h8
  by_cases h16 : i < 16
  · exact one_exterior_blocks_2 (Nat.le_of_not_gt h8) h16
  by_cases h24 : i < 24
  · exact one_exterior_blocks_3 (Nat.le_of_not_gt h16) h24
  exact one_exterior_blocks_4 (Nat.le_of_not_gt h24) hi

/-- A small binary candidate using one of the first nine exteriors and at most
two free core factors fails to divide the binary seed. -/
theorem far_small_binary_one_exterior_not_dvd {s d M j : ℕ}
    (hs : s ∈ farSingleSophieTwoBinaryIndexList) (hd : d ∈ farNinePrimeList)
    (hM : M ∈ farTwoFreeMultiplierList) (hj : j ≤ 23)
    (hxLo : 58922351164924629223 ≤ 2 * 11 ^ j * (d * M) - 1)
    (hxHi : 2 * 11 ^ j * (d * M) - 1 < 10 ^ 45)
    (hOrder : (4 * s) ∣ (2 * 11 ^ j * (d * M) - 1) - 1) :
    ¬ (2 * 11 ^ j * (d * M) - 1) ∣ 2 ^ (2 * s) + 1 := by
  have hdFlat : d ∈ oneExteriorParentBlocks.flatten := by
    rw [flatten_oneExteriorParentBlocks]
    exact hd
  obtain ⟨block, hBlock, hdBlock⟩ := List.mem_flatten.mp hdFlat
  obtain ⟨i, hi, hBlockEq⟩ := List.mem_iff_getElem.mp hBlock
  have hCheck : oneExteriorParentsCheck block = true := by
    simpa only [getElem!_pos oneExteriorParentBlocks i hi, hBlockEq] using one_exterior_checks hi
  have hListCheck := List.all_eq_true.mp hCheck d hdBlock
  have hCoefficient : 2 ≤ 2 * 11 ^ j :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hSuccessor : 2 * 11 ^ j * (d * M) ≤ 10 ^ 45 := by omega
  have hBound : 2 * (d * M) ≤ 10 ^ 45 :=
    (Nat.mul_le_mul_right _ hCoefficient).trans hSuccessor
  exact result_of_small_core_list_check hListCheck hs (mem_oneExteriorProducts hM hBound)
    (hj.trans (by decide : 23 ≤ 42)) hxLo hxHi hOrder

#print axioms far_two_free_multiplier_mem
#print axioms far_small_binary_one_exterior_not_dvd

end OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks
