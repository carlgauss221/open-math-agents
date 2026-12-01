import Erdos1052Z11FarUpperMiddleElevenNestedCoreTransfer
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0000
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0001
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0002
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0003
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0004
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0005
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0006
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0007
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0008
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0010
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0011
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0014
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0017
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0020
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0023
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0026
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0029
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0033
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0039
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0049
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0065
import Erdos1052Z11FarUpperMiddleElevenNestedCoreCommonRows0102
import Erdos1052Z11FarUpperMiddleElevenNestedCoreFirstRows0000
import Erdos1052Z11FarUpperMiddleElevenNestedCoreFirstRows0001
import Erdos1052Z11FarUpperMiddleElevenNestedCoreFirstRows0006
import Erdos1052Z11FarUpperMiddleElevenNestedCoreFirstRows0027
import Erdos1052Z11FarUpperMiddleElevenNestedCoreExtraRows0000
import Erdos1052Z11FarUpperMiddleElevenNestedCoreExtraRows0004
import Erdos1052Z11FarUpperMiddleElevenNestedCoreExtraRows0010
import Erdos1052Z11FarUpperMiddleElevenNestedCoreExtraRows0021
import Erdos1052Z11FarUpperMiddleElevenNestedCoreExtraRows0035
import Erdos1052Z11FarUpperMiddleElevenNestedCoreExtraRows0075
import Erdos1052Z11FarUpperMiddleElevenNestedCoreExtraRows0474
import Erdos1052Z11FarUpperMiddleElevenNestedCoreSecondRows0000
import Erdos1052Z11FarUpperMiddleElevenNestedCoreSecondRows0002
import Erdos1052Z11FarUpperMiddleElevenNestedCoreSecondRows0006
import Erdos1052Z11FarUpperMiddleElevenNestedCoreSecondRows0014
import Erdos1052Z11FarUpperMiddleElevenNestedCoreSecondRows0226

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)

set_option maxRecDepth 28000
set_option maxHeartbeats 22000000

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

private theorem nested_common_checked :
    nestedCoreCheck 57541523965341613 farSmallBinaryCommonMultipliers = true := by
  have h : nestedCoreCheck 57541523965341613 ((farSmallBinaryCommonMultipliers.drop 0).take 484) = true :=
    nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 0) (n := 14) (m := 470)
      (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 0) (n := 5) (m := 9)
        (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 0) (n := 2) (m := 3)
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 0) (n := 1) (m := 1)
            (upper_middle_nested_common_slice_0000)
            (upper_middle_nested_common_slice_0001))
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 2) (n := 1) (m := 2)
            (upper_middle_nested_common_slice_0002)
            (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 3) (n := 1) (m := 1)
              (upper_middle_nested_common_slice_0003)
              (upper_middle_nested_common_slice_0004))))
        (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 5) (n := 3) (m := 6)
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 5) (n := 1) (m := 2)
            (upper_middle_nested_common_slice_0005)
            (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 6) (n := 1) (m := 1)
              (upper_middle_nested_common_slice_0006)
              (upper_middle_nested_common_slice_0007)))
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 8) (n := 2) (m := 4)
            (upper_middle_nested_common_slice_0008)
            (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 10) (n := 1) (m := 3)
              (upper_middle_nested_common_slice_0010)
              (upper_middle_nested_common_slice_0011)))))
      (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 14) (n := 15) (m := 455)
        (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 14) (n := 6) (m := 9)
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 14) (n := 3) (m := 3)
            (upper_middle_nested_common_slice_0014)
            (upper_middle_nested_common_slice_0017))
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 20) (n := 3) (m := 6)
            (upper_middle_nested_common_slice_0020)
            (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 23) (n := 3) (m := 3)
              (upper_middle_nested_common_slice_0023)
              (upper_middle_nested_common_slice_0026))))
        (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 29) (n := 20) (m := 435)
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 29) (n := 4) (m := 16)
            (upper_middle_nested_common_slice_0029)
            (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 33) (n := 6) (m := 10)
              (upper_middle_nested_common_slice_0033)
              (upper_middle_nested_common_slice_0039)))
          (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 49) (n := 16) (m := 419)
            (upper_middle_nested_common_slice_0049)
            (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryCommonMultipliers) (offset := 65) (n := 37) (m := 382)
              (upper_middle_nested_common_slice_0065)
              (upper_middle_nested_common_slice_0102)))))
  have hLength : farSmallBinaryCommonMultipliers.length ≤ 484 := by decide +kernel
  rwa [List.drop_zero, List.take_of_length_le hLength] at h

private theorem nested_first_checked :
    nestedCoreCheck 57541523965341613 farSmallBinaryFirstOnlyMultipliers = true := by
  have h : nestedCoreCheck 57541523965341613 ((farSmallBinaryFirstOnlyMultipliers.drop 0).take 228) = true :=
    nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryFirstOnlyMultipliers) (offset := 0) (n := 6) (m := 222)
      (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryFirstOnlyMultipliers) (offset := 0) (n := 1) (m := 5)
        (upper_middle_nested_first_slice_0000)
        (upper_middle_nested_first_slice_0001))
      (nested_core_slice_append (b := 57541523965341613) (xs := farSmallBinaryFirstOnlyMultipliers) (offset := 6) (n := 21) (m := 201)
        (upper_middle_nested_first_slice_0006)
        (upper_middle_nested_first_slice_0027))
  have hLength : farSmallBinaryFirstOnlyMultipliers.length ≤ 228 := by decide +kernel
  rwa [List.drop_zero, List.take_of_length_le hLength] at h

private theorem nested_extra_checked :
    nestedSecondExtraCheck farSmallBinaryCommonMultipliers = true := by
  have h : nestedSecondExtraCheck ((farSmallBinaryCommonMultipliers.drop 0).take 484) = true :=
    nested_second_extra_slice_append (xs := farSmallBinaryCommonMultipliers) (offset := 0) (n := 21) (m := 463)
      (nested_second_extra_slice_append (xs := farSmallBinaryCommonMultipliers) (offset := 0) (n := 4) (m := 17)
        (upper_middle_nested_extra_slice_0000)
        (nested_second_extra_slice_append (xs := farSmallBinaryCommonMultipliers) (offset := 4) (n := 6) (m := 11)
          (upper_middle_nested_extra_slice_0004)
          (upper_middle_nested_extra_slice_0010)))
      (nested_second_extra_slice_append (xs := farSmallBinaryCommonMultipliers) (offset := 21) (n := 54) (m := 409)
        (nested_second_extra_slice_append (xs := farSmallBinaryCommonMultipliers) (offset := 21) (n := 14) (m := 40)
          (upper_middle_nested_extra_slice_0021)
          (upper_middle_nested_extra_slice_0035))
        (nested_second_extra_slice_append (xs := farSmallBinaryCommonMultipliers) (offset := 75) (n := 399) (m := 10)
          (upper_middle_nested_extra_slice_0075)
          (upper_middle_nested_extra_slice_0474)))
  have hLength : farSmallBinaryCommonMultipliers.length ≤ 484 := by decide +kernel
  rwa [List.drop_zero, List.take_of_length_le hLength] at h

private theorem nested_second_checked :
    nestedCoreCheck 57541523968855453 farSmallBinarySecondOnlyMultipliers = true := by
  have h : nestedCoreCheck 57541523968855453 ((farSmallBinarySecondOnlyMultipliers.drop 0).take 265) = true :=
    nested_core_slice_append (b := 57541523968855453) (xs := farSmallBinarySecondOnlyMultipliers) (offset := 0) (n := 6) (m := 259)
      (nested_core_slice_append (b := 57541523968855453) (xs := farSmallBinarySecondOnlyMultipliers) (offset := 0) (n := 2) (m := 4)
        (upper_middle_nested_second_slice_0000)
        (upper_middle_nested_second_slice_0002))
      (nested_core_slice_append (b := 57541523968855453) (xs := farSmallBinarySecondOnlyMultipliers) (offset := 6) (n := 8) (m := 251)
        (upper_middle_nested_second_slice_0006)
        (nested_core_slice_append (b := 57541523968855453) (xs := farSmallBinarySecondOnlyMultipliers) (offset := 14) (n := 212) (m := 39)
          (upper_middle_nested_second_slice_0014)
          (upper_middle_nested_second_slice_0226)))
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

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
