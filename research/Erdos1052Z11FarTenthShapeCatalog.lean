import Erdos1052Z11FarTenthShapeWindow
import Erdos1052Z11FarTenthShapeCommonCoverage1
import Erdos1052Z11FarTenthShapeCommonCoverage2
import Erdos1052Z11FarTenthShapeCommonCoverage3
import Erdos1052Z11FarTenthShapeFirstCoverage1
import Erdos1052Z11FarTenthShapeSecondCoverage1
import Erdos1052Z11FarTenthShapeSourceCoverage1
import Erdos1052Z11FarTenthShapeSourceCoverage2
import Erdos1052Z11FarTenthShapeSourceCoverage3
import Erdos1052Z11FarTenthShapeSourceCoverage4
import Erdos1052Z11FarTenthShapeSourceCoverage5
import Erdos1052Z11FarTenthShapeSourceCoverage6

namespace OMA.Erdos1052Z11FarTenthShapeCatalog

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)

set_option maxRecDepth 35000
set_option maxHeartbeats 50000000

private theorem far_tenth_shape_common_coverage :
    farSmallBinaryCommonMultipliers.all farTenthMultiplierCheck = true := by
  exact far_tenth_shape_slice_check_full (n := 484) (by decide +kernel)
    (far_tenth_shape_slice_check_append (start := 0) (n := 8) (m := 476)
      (far_tenth_shape_common_slice_0)
      (far_tenth_shape_slice_check_append (start := 8) (n := 19) (m := 457)
        (far_tenth_shape_common_slice_8)
        (far_tenth_shape_common_slice_27)))

private theorem far_tenth_shape_first_coverage :
    farSmallBinaryFirstOnlyMultipliers.all farTenthMultiplierCheck = true := by
  exact far_tenth_shape_slice_check_full (n := 228) (by decide +kernel)
    (far_tenth_shape_first_slice_0)

private theorem far_tenth_shape_second_coverage :
    farSmallBinarySecondOnlyMultipliers.all farTenthMultiplierCheck = true := by
  exact far_tenth_shape_slice_check_full (n := 265) (by decide +kernel)
    (far_tenth_shape_second_slice_0)

private theorem far_tenth_shape_source_coverage :
    farNinePrimeList.all farTenthSourceCheck = true := by
  exact far_tenth_shape_slice_check_full (n := 737) (by decide +kernel)
    (far_tenth_shape_slice_check_append (start := 0) (n := 134) (m := 603)
      (far_tenth_shape_slice_check_append (start := 0) (n := 30) (m := 104)
        (far_tenth_shape_source_slice_0)
        (far_tenth_shape_slice_check_append (start := 30) (n := 42) (m := 62)
          (far_tenth_shape_source_slice_30)
          (far_tenth_shape_source_slice_72)))
      (far_tenth_shape_slice_check_append (start := 134) (n := 95) (m := 508)
        (far_tenth_shape_source_slice_134)
        (far_tenth_shape_slice_check_append (start := 229) (n := 195) (m := 313)
          (far_tenth_shape_source_slice_229)
          (far_tenth_shape_source_slice_424))))

theorem far_tenth_shape_list_length : farTenthShapeList.length = 37722 :=
  (OMA.Erdos1052Z11NearExactTenSeedCore.CoreTree.valid_spec far_tenth_shape_tree_valid).1

/-- The catalog contains every far tenth exterior with the stated successor shape. -/
theorem far_tenth_shape_mem {b x a j M : ℕ}
    (hxLo : farTenthShapeFloor ≤ x) (hxHi : x < farTenthShapeLimit)
    (ha : 1 ≤ a) (hj : j ≤ 30)
    (hM : M ∈ farSmallBinaryCoreMultiplierList b ∨
      ∃ d ∈ farNinePrimeList, ∃ k ∈ farTwoFreeMultiplierList, M = d * k)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * M) : x ∈ farTenthShapeList := by
  apply far_tenth_multiplier_check_sound _ (far_tenth_shape_candidate_mem hxLo hxHi ha hj hShape)
  rcases hM with hCore | ⟨d, hd, k, hk, rfl⟩
  · unfold farSmallBinaryCoreMultiplierList at hCore
    rcases List.mem_append.mp hCore with hCommon | hOther
    · exact List.all_eq_true.mp far_tenth_shape_common_coverage M hCommon
    · split at hOther
      · exact List.all_eq_true.mp far_tenth_shape_first_coverage M hOther
      · exact List.all_eq_true.mp far_tenth_shape_second_coverage M hOther
  · exact List.all_eq_true.mp
      (List.all_eq_true.mp far_tenth_shape_source_coverage d hd) k hk

#print axioms far_tenth_shape_mem

end OMA.Erdos1052Z11FarTenthShapeCatalog
