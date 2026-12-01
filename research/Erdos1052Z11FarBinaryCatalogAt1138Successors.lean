import Erdos1052Z11FarBinaryCatalogAt1138CoreChecks
import Erdos1052Z11FarBinaryCatalogAt1138OneChecks00
import Erdos1052Z11FarBinaryCatalogAt1138OneChecks01
import Erdos1052Z11FarBinaryCatalogAt1138OneChecks02
import Erdos1052Z11FarBinaryCatalogAt1138OneChecks03
import Erdos1052Z11FarBinaryCatalogAt1138OneChecks04
import Erdos1052Z11FarBinaryCatalogAt1138OneChecks05
import Erdos1052Z11FarBinaryCatalogAt1138OneChecks06
import Erdos1052Z11FarBinaryCatalogAt1138OneChecks07
import Erdos1052Z11FarBinaryCatalogAt1138TwoChecks00
import Erdos1052Z11FarBinaryCatalogAt1138TwoChecks01
import Erdos1052Z11FarShortElevenSlices
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks
  (oneExteriorParentBlocks flatten_oneExteriorParentBlocks length_oneExteriorParentBlocks
    mem_oneExteriorProducts oneExteriorProducts)
open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks
  (twoExteriorLeftFactors twoExteriorProducts two_exterior_product_mem)
open OMA.Erdos1052Z11FarShortElevenCatalogSuccessors (ShortElevenCatalogMultiplier)
open OMA.Erdos1052Z11FarShortElevenSeedShapes (all_of_slices)

set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 7500

private theorem core_check {b : ℕ} (hb : b ∈ partners) :
    binaryCatalogAt1138ProductCheck (farSmallBinaryCoreMultiplierList b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact binary_catalog_at_1138_core_check_first
  · exact binary_catalog_at_1138_core_check_second

private theorem one_block_check (i : ℕ) (hi : i < 32) :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact binary_catalog_at_1138_one_block_00
  · exact binary_catalog_at_1138_one_block_01
  · exact binary_catalog_at_1138_one_block_02
  · exact binary_catalog_at_1138_one_block_03
  · exact binary_catalog_at_1138_one_block_04
  · exact binary_catalog_at_1138_one_block_05
  · exact binary_catalog_at_1138_one_block_06
  · exact binary_catalog_at_1138_one_block_07
  · exact binary_catalog_at_1138_one_block_08
  · exact binary_catalog_at_1138_one_block_09
  · exact binary_catalog_at_1138_one_block_10
  · exact binary_catalog_at_1138_one_block_11
  · exact binary_catalog_at_1138_one_block_12
  · exact binary_catalog_at_1138_one_block_13
  · exact binary_catalog_at_1138_one_block_14
  · exact binary_catalog_at_1138_one_block_15
  · exact binary_catalog_at_1138_one_block_16
  · exact binary_catalog_at_1138_one_block_17
  · exact binary_catalog_at_1138_one_block_18
  · exact binary_catalog_at_1138_one_block_19
  · exact binary_catalog_at_1138_one_block_20
  · exact binary_catalog_at_1138_one_block_21
  · exact binary_catalog_at_1138_one_block_22
  · exact binary_catalog_at_1138_one_block_23
  · exact binary_catalog_at_1138_one_block_24
  · exact binary_catalog_at_1138_one_block_25
  · exact binary_catalog_at_1138_one_block_26
  · exact binary_catalog_at_1138_one_block_27
  · exact binary_catalog_at_1138_one_block_28
  · exact binary_catalog_at_1138_one_block_29
  · exact binary_catalog_at_1138_one_block_30
  · exact binary_catalog_at_1138_one_block_31

private theorem one_check {d : ℕ} (hd : d ∈ farNinePrimeList) :
    binaryCatalogAt1138ProductCheck (oneExteriorProducts d) = true := by
  have hdFlat : d ∈ oneExteriorParentBlocks.flatten := by
    rwa [flatten_oneExteriorParentBlocks]
  obtain ⟨block, hBlock, hdBlock⟩ := List.mem_flatten.mp hdFlat
  obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hBlock
  have hi32 : i < 32 := length_oneExteriorParentBlocks ▸ hi
  have hCheck : binaryCatalogAt1138OneParentCheck block = true := by
    simpa only [getElem!_pos oneExteriorParentBlocks i hi, hAt] using one_block_check i hi32
  exact List.all_eq_true.mp hCheck d hdBlock

private theorem two_left_checks :
    twoExteriorLeftFactors.all binaryCatalogAt1138TwoLeftCheck = true := by
  apply all_of_slices (size := 8) (parts := 8)
  · decide
  · decide +kernel
  · intro i hi
    interval_cases i
    · exact binary_catalog_at_1138_two_slice_00
    · exact binary_catalog_at_1138_two_slice_01
    · exact binary_catalog_at_1138_two_slice_02
    · exact binary_catalog_at_1138_two_slice_03
    · exact binary_catalog_at_1138_two_slice_04
    · exact binary_catalog_at_1138_two_slice_05
    · exact binary_catalog_at_1138_two_slice_06
    · exact binary_catalog_at_1138_two_slice_07

private theorem two_check :
    binaryCatalogAt1138ProductCheck (twoExteriorProducts twoExteriorLeftFactors) = true := by
  unfold binaryCatalogAt1138ProductCheck
  apply List.all_eq_true.mpr
  intro M hM
  unfold twoExteriorProducts at hM
  obtain ⟨d, hd, hProd⟩ := List.mem_flatMap.mp hM
  have hMem : M ∈ twoExteriorProducts [d] := by
    unfold twoExteriorProducts
    exact List.mem_flatMap.mpr ⟨d, List.mem_cons_self, hProd⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp two_left_checks d hd) M hMem

/-- At the additional binary indices in the 1138 window, a small seed divisor needs an exterior
factor of its successor outside the cataloged prefix. -/
theorem far_binary_catalog_shape_not_dvd_at_1138 {b t q j M : ℕ}
    (hb : b ∈ partners) (ht : t ∈ binaryCatalogAt1138Halves)
    (hLo : 58922351164924629223 ≤ q) (hHi : q < 10 ^ 45)
    (hOrder : 4 * t ∣ q - 1) (hShape : q + 1 = 2 * 11 ^ j * M)
    (hSupport : ShortElevenCatalogMultiplier b j M) : ¬ q ∣ 1 + 2 ^ (2 * t) := by
  have hBound : 2 * M ≤ 10 ^ 45 := calc
    _ ≤ (2 * 11 ^ j) * M :=
      Nat.mul_le_mul_right M (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2
          (show 1 ≤ (11 : ℕ) ^ j from Nat.pow_pos (by decide)))
    _ = q + 1 := hShape.symm
    _ ≤ _ := Nat.succ_le_of_lt hHi
  rcases hSupport with ⟨hj, hM⟩ | ⟨hj, d, hd, f, hf, rfl⟩ | ⟨hj, d, hd, f, hf, hNe, rfl⟩
  · exact not_dvd_of_binary_catalog_at_1138_product_check (core_check hb) ht hM hj hLo hHi hOrder hShape
  · exact not_dvd_of_binary_catalog_at_1138_product_check (one_check hd) ht
      (mem_oneExteriorProducts hf hBound) (by omega) hLo hHi hOrder hShape
  · have hM : d * f ∈ twoExteriorProducts twoExteriorLeftFactors := by
      rcases lt_or_gt_of_ne hNe with hLt | hGt
      · exact two_exterior_product_mem hd hf hLt hBound
      · rw [Nat.mul_comm d f] at hBound ⊢
        exact two_exterior_product_mem hf hd hGt hBound
    exact not_dvd_of_binary_catalog_at_1138_product_check two_check ht hM (by omega) hLo hHi hOrder hShape

#print axioms far_binary_catalog_shape_not_dvd_at_1138

end OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors
