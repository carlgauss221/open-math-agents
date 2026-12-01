import Erdos1052Z11FarShortElevenCatalogCoreChecks
import Erdos1052Z11FarShortElevenCatalogOneChecks00
import Erdos1052Z11FarShortElevenCatalogOneChecks01
import Erdos1052Z11FarShortElevenCatalogOneChecks02
import Erdos1052Z11FarShortElevenCatalogOneChecks03
import Erdos1052Z11FarShortElevenCatalogOneChecks04
import Erdos1052Z11FarShortElevenCatalogOneChecks05
import Erdos1052Z11FarShortElevenCatalogOneChecks06
import Erdos1052Z11FarShortElevenCatalogOneChecks07
import Erdos1052Z11FarShortElevenCatalogTwoChecks00
import Erdos1052Z11FarShortElevenCatalogTwoChecks01
import Erdos1052Z11FarShortElevenSlices
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11FarShortElevenCatalogSuccessors

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks
  (oneExteriorParentBlocks flatten_oneExteriorParentBlocks length_oneExteriorParentBlocks
    mem_oneExteriorProducts oneExteriorProducts)
open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks
  (twoExteriorLeftFactors twoExteriorProducts two_exterior_product_mem)
open OMA.Erdos1052Z11FarShortElevenSeedShapes (all_of_slices)

set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500

private theorem core_check {b : ℕ} (hb : b ∈ partners) :
    shortCatalogProductCheck (farSmallBinaryCoreMultiplierList b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact short_catalog_core_check_first
  · exact short_catalog_core_check_second

private theorem one_block_check (i : ℕ) (hi : i < 32) :
    shortCatalogOneParentCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact short_catalog_one_block_00
  · exact short_catalog_one_block_01
  · exact short_catalog_one_block_02
  · exact short_catalog_one_block_03
  · exact short_catalog_one_block_04
  · exact short_catalog_one_block_05
  · exact short_catalog_one_block_06
  · exact short_catalog_one_block_07
  · exact short_catalog_one_block_08
  · exact short_catalog_one_block_09
  · exact short_catalog_one_block_10
  · exact short_catalog_one_block_11
  · exact short_catalog_one_block_12
  · exact short_catalog_one_block_13
  · exact short_catalog_one_block_14
  · exact short_catalog_one_block_15
  · exact short_catalog_one_block_16
  · exact short_catalog_one_block_17
  · exact short_catalog_one_block_18
  · exact short_catalog_one_block_19
  · exact short_catalog_one_block_20
  · exact short_catalog_one_block_21
  · exact short_catalog_one_block_22
  · exact short_catalog_one_block_23
  · exact short_catalog_one_block_24
  · exact short_catalog_one_block_25
  · exact short_catalog_one_block_26
  · exact short_catalog_one_block_27
  · exact short_catalog_one_block_28
  · exact short_catalog_one_block_29
  · exact short_catalog_one_block_30
  · exact short_catalog_one_block_31

private theorem one_check {d : ℕ} (hd : d ∈ farNinePrimeList) :
    shortCatalogProductCheck (oneExteriorProducts d) = true := by
  have hdFlat : d ∈ oneExteriorParentBlocks.flatten := by
    rwa [flatten_oneExteriorParentBlocks]
  obtain ⟨block, hBlock, hdBlock⟩ := List.mem_flatten.mp hdFlat
  obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hBlock
  have hi32 : i < 32 := length_oneExteriorParentBlocks ▸ hi
  have hCheck : shortCatalogOneParentCheck block = true := by
    simpa only [getElem!_pos oneExteriorParentBlocks i hi, hAt] using one_block_check i hi32
  exact List.all_eq_true.mp hCheck d hdBlock

private theorem two_left_checks :
    twoExteriorLeftFactors.all shortCatalogTwoLeftCheck = true := by
  apply all_of_slices (size := 8) (parts := 8)
  · decide
  · decide +kernel
  · intro i hi
    interval_cases i
    · exact short_catalog_two_slice_00
    · exact short_catalog_two_slice_01
    · exact short_catalog_two_slice_02
    · exact short_catalog_two_slice_03
    · exact short_catalog_two_slice_04
    · exact short_catalog_two_slice_05
    · exact short_catalog_two_slice_06
    · exact short_catalog_two_slice_07

private theorem two_check :
    shortCatalogProductCheck (twoExteriorProducts twoExteriorLeftFactors) = true := by
  unfold shortCatalogProductCheck
  apply List.all_eq_true.mpr
  intro M hM
  unfold twoExteriorProducts at hM
  obtain ⟨d, hd, hProd⟩ := List.mem_flatMap.mp hM
  have hMem : M ∈ twoExteriorProducts [d] := by
    unfold twoExteriorProducts
    exact List.mem_flatMap.mpr ⟨d, List.mem_cons_self, hProd⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp two_left_checks d hd) M hMem

/-- In the four short eleven rows, a small seed divisor needs an exterior
factor of its successor outside the cataloged prefix. -/
theorem far_short_eleven_catalog_shape_not_dvd {b t q j M : ℕ}
    (hb : b ∈ partners) (ht : t ∈ shortCatalogElevenHalves)
    (hLo : 58922351164924629223 ≤ q) (hHi : q < 10 ^ 45)
    (hOrder : 4 * t ∣ q - 1) (hShape : q + 1 = 2 * 11 ^ j * M)
    (hSupport : ShortElevenCatalogMultiplier b j M) : ¬ q ∣ 1 + 11 ^ (2 * t) := by
  have hBound : 2 * M ≤ 10 ^ 45 := calc
    _ ≤ (2 * 11 ^ j) * M :=
      Nat.mul_le_mul_right M (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2
          (show 1 ≤ (11 : ℕ) ^ j from Nat.pow_pos (by decide)))
    _ = q + 1 := hShape.symm
    _ ≤ _ := Nat.succ_le_of_lt hHi
  rcases hSupport with ⟨hj, hM⟩ | ⟨hj, d, hd, f, hf, rfl⟩ | ⟨hj, d, hd, f, hf, hNe, rfl⟩
  · exact not_dvd_of_short_catalog_product_check (core_check hb) ht hM hj hLo hHi hOrder hShape
  · exact not_dvd_of_short_catalog_product_check (one_check hd) ht
      (mem_oneExteriorProducts hf hBound) (by omega) hLo hHi hOrder hShape
  · have hM : d * f ∈ twoExteriorProducts twoExteriorLeftFactors := by
      rcases lt_or_gt_of_ne hNe with hLt | hGt
      · exact two_exterior_product_mem hd hf hLt hBound
      · rw [Nat.mul_comm d f] at hBound ⊢
        exact two_exterior_product_mem hf hd hGt hBound
    exact not_dvd_of_short_catalog_product_check two_check ht hM (by omega) hLo hHi hOrder hShape

#print axioms far_short_eleven_catalog_shape_not_dvd

end OMA.Erdos1052Z11FarShortElevenCatalogSuccessors
