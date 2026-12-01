import Erdos1052Z11FarMiddleElevenNestedCoreTransfer
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0000
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0001
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0002
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0003
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0004
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0006
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0007
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0009
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0011
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0015
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0019
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0023
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0028
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0033
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0042
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0056
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0090
import Erdos1052Z11FarMiddleElevenNestedCoreCommonRows0386
import Erdos1052Z11FarMiddleElevenNestedCoreFirstRows0000
import Erdos1052Z11FarMiddleElevenNestedCoreFirstRows0003
import Erdos1052Z11FarMiddleElevenNestedCoreFirstRows0015
import Erdos1052Z11FarMiddleElevenNestedCoreExtraRows0000
import Erdos1052Z11FarMiddleElevenNestedCoreExtraRows0006
import Erdos1052Z11FarMiddleElevenNestedCoreExtraRows0016
import Erdos1052Z11FarMiddleElevenNestedCoreExtraRows0032
import Erdos1052Z11FarMiddleElevenNestedCoreExtraRows0070
import Erdos1052Z11FarMiddleElevenNestedCoreSecondRows0000
import Erdos1052Z11FarMiddleElevenNestedCoreSecondRows0003
import Erdos1052Z11FarMiddleElevenNestedCoreSecondRows0008
import Erdos1052Z11FarMiddleElevenNestedCoreSecondRows0039

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

private theorem nested_common_checked :
    nestedCoreCheck 57541523965341613 farSmallBinaryCommonMultipliers = true := by
  have h : nestedCoreCheck 57541523965341613 ((farSmallBinaryCommonMultipliers.drop 0).take 484) = true :=
    nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 0) (n := 15) (m := 469)
      (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 0) (n := 4) (m := 11)
        (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 0) (n := 2) (m := 2)
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 0) (n := 1) (m := 1)
            (middle_nested_common_slice_0000)
            (middle_nested_common_slice_0001))
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 2) (n := 1) (m := 1)
            (middle_nested_common_slice_0002)
            (middle_nested_common_slice_0003)))
        (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 4) (n := 3) (m := 8)
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 4) (n := 2) (m := 1)
            (middle_nested_common_slice_0004)
            (middle_nested_common_slice_0006))
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 7) (n := 2) (m := 6)
            (middle_nested_common_slice_0007)
            (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 9) (n := 2) (m := 4)
              (middle_nested_common_slice_0009)
              (middle_nested_common_slice_0011)))))
      (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 15) (n := 18) (m := 451)
        (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 15) (n := 8) (m := 10)
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 15) (n := 4) (m := 4)
            (middle_nested_common_slice_0015)
            (middle_nested_common_slice_0019))
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 23) (n := 5) (m := 5)
            (middle_nested_common_slice_0023)
            (middle_nested_common_slice_0028)))
        (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 33) (n := 23) (m := 428)
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 33) (n := 9) (m := 14)
            (middle_nested_common_slice_0033)
            (middle_nested_common_slice_0042))
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 56) (n := 34) (m := 394)
            (middle_nested_common_slice_0056)
            (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 90) (n := 296) (m := 98)
              (middle_nested_common_slice_0090)
              (middle_nested_common_slice_0386)))))
  have hLength : farSmallBinaryCommonMultipliers.length ≤ 484 := by decide +kernel
  rwa [List.drop_zero, List.take_of_length_le hLength] at h

private theorem nested_first_checked :
    nestedCoreCheck 57541523965341613 farSmallBinaryFirstOnlyMultipliers = true := by
  have h : nestedCoreCheck 57541523965341613 ((farSmallBinaryFirstOnlyMultipliers.drop 0).take 228) = true :=
    nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryFirstOnlyMultipliers) (offset := 0) (n := 3) (m := 225)
      (middle_nested_first_slice_0000)
      (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryFirstOnlyMultipliers) (offset := 3) (n := 12) (m := 213)
        (middle_nested_first_slice_0003)
        (middle_nested_first_slice_0015))
  have hLength : farSmallBinaryFirstOnlyMultipliers.length ≤ 228 := by decide +kernel
  rwa [List.drop_zero, List.take_of_length_le hLength] at h

private theorem nested_extra_checked :
    nestedSecondExtraCheck farSmallBinaryCommonMultipliers = true := by
  have h : nestedSecondExtraCheck ((farSmallBinaryCommonMultipliers.drop 0).take 484) = true :=
    nested_second_extra_slice_append (xs := farSmallBinaryCommonMultipliers) (offset := 0) (n := 16) (m := 468)
      (nested_second_extra_slice_append (xs := farSmallBinaryCommonMultipliers) (offset := 0) (n := 6) (m := 10)
        (middle_nested_extra_slice_0000)
        (middle_nested_extra_slice_0006))
      (nested_second_extra_slice_append (xs := farSmallBinaryCommonMultipliers) (offset := 16) (n := 16) (m := 452)
        (middle_nested_extra_slice_0016)
        (nested_second_extra_slice_append (xs := farSmallBinaryCommonMultipliers) (offset := 32) (n := 38) (m := 414)
          (middle_nested_extra_slice_0032)
          (middle_nested_extra_slice_0070)))
  have hLength : farSmallBinaryCommonMultipliers.length ≤ 484 := by decide +kernel
  rwa [List.drop_zero, List.take_of_length_le hLength] at h

private theorem nested_second_checked :
    nestedCoreCheck 57541523968855453 farSmallBinarySecondOnlyMultipliers = true := by
  have h : nestedCoreCheck 57541523968855453 ((farSmallBinarySecondOnlyMultipliers.drop 0).take 265) = true :=
    nested_core_slice_append (b := 57541523968855453) (xs := farSmallBinarySecondOnlyMultipliers) (offset := 0) (n := 8) (m := 257)
      (nested_core_slice_append (b := 57541523968855453) (xs := farSmallBinarySecondOnlyMultipliers) (offset := 0) (n := 3) (m := 5)
        (middle_nested_second_slice_0000)
        (middle_nested_second_slice_0003))
      (nested_core_slice_append (b := 57541523968855453) (xs := farSmallBinarySecondOnlyMultipliers) (offset := 8) (n := 31) (m := 226)
        (middle_nested_second_slice_0008)
        (middle_nested_second_slice_0039))
  have hLength : farSmallBinarySecondOnlyMultipliers.length ≤ 265 := by decide +kernel
  rwa [List.drop_zero, List.take_of_length_le hLength] at h

/-- The nested scan covers the core multipliers of either of the two profiles. -/
theorem nested_core_checks {b : ℕ} (hb : b ∈ partners) :
    nestedCoreCheck b (farSmallBinaryCoreMultiplierList b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · rw [farSmallBinaryCoreMultiplierList, if_pos rfl]
    exact nestedCoreCheck_append nested_common_checked nested_first_checked
  · rw [farSmallBinaryCoreMultiplierList, if_neg (by decide : (57541523968855453 : ℕ) ≠ 57541523965341613)]
    exact nestedCoreCheck_append (nested_second_check_of_first nested_common_checked nested_extra_checked)
      nested_second_checked

#print axioms nested_core_checks

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
