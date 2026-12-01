import Erdos1052Z11FarShortElevenNestedCoreSupport
import Erdos1052Z11FarShortElevenNestedCoreTransfer
import Erdos1052Z11FarShortElevenNestedCoreRows0_0000
import Erdos1052Z11FarShortElevenNestedCoreRows0_0001
import Erdos1052Z11FarShortElevenNestedCoreRows0_0003
import Erdos1052Z11FarShortElevenNestedCoreRows0_0005
import Erdos1052Z11FarShortElevenNestedCoreRows0_0007
import Erdos1052Z11FarShortElevenNestedCoreRows0_0008
import Erdos1052Z11FarShortElevenNestedCoreRows0_0010
import Erdos1052Z11FarShortElevenNestedCoreRows0_0012
import Erdos1052Z11FarShortElevenNestedCoreRows0_0016
import Erdos1052Z11FarShortElevenNestedCoreRows0_0019
import Erdos1052Z11FarShortElevenNestedCoreRows0_0023
import Erdos1052Z11FarShortElevenNestedCoreRows0_0027
import Erdos1052Z11FarShortElevenNestedCoreRows0_0031
import Erdos1052Z11FarShortElevenNestedCoreRows0_0037
import Erdos1052Z11FarShortElevenNestedCoreRows0_0047
import Erdos1052Z11FarShortElevenNestedCoreRows0_0066
import Erdos1052Z11FarShortElevenNestedCoreRows0_0123
import Erdos1052Z11FarShortElevenNestedCoreRows0_0484
import Erdos1052Z11FarShortElevenNestedCoreRows0_0486
import Erdos1052Z11FarShortElevenNestedCoreRows0_0495
import Erdos1052Z11FarShortElevenNestedCoreRows1_0000
import Erdos1052Z11FarShortElevenNestedCoreRows1_0001
import Erdos1052Z11FarShortElevenNestedCoreRows1_0003
import Erdos1052Z11FarShortElevenNestedCoreRows1_0005
import Erdos1052Z11FarShortElevenNestedCoreRows1_0007
import Erdos1052Z11FarShortElevenNestedCoreSecondExtraRows_0010
import Erdos1052Z11FarShortElevenNestedCoreSecondExtraRows_0017
import Erdos1052Z11FarShortElevenNestedCoreSecondExtraRows_0025
import Erdos1052Z11FarShortElevenNestedCoreSecondExtraRows_0036
import Erdos1052Z11FarShortElevenNestedCoreSecondExtraRows_0058
import Erdos1052Z11FarShortElevenNestedCoreSecondExtraRows_0145
import Erdos1052Z11FarShortElevenNestedCoreSecondTailRows_0484
import Erdos1052Z11FarShortElevenNestedCoreSecondTailRows_0487
import Erdos1052Z11FarShortElevenNestedCoreSecondTailRows_0492
import Erdos1052Z11FarShortElevenNestedCoreSecondTailRows_0526

namespace OMA.Erdos1052Z11FarShortElevenPrimeNested

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
  (farSmallBinaryCoreMultiplierList farSmallBinaryCommonMultipliers
    farSmallBinaryFirstOnlyMultipliers farSmallBinarySecondOnlyMultipliers)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

private theorem nested_first_core :
    nestedCoreCheck 57541523965341613 (farSmallBinaryCoreMultiplierList 57541523965341613) = true := by
  have h : nestedCoreCheck 57541523965341613
      (((farSmallBinaryCoreMultiplierList 57541523965341613).drop 0).take 712) = true :=
    (@nested_core_slice_append 57541523965341613 0 1 711 nested_core_slice_0_0000
    (@nested_core_slice_append 57541523965341613 1 2 709 nested_core_slice_0_0001
    (@nested_core_slice_append 57541523965341613 3 2 707 nested_core_slice_0_0003
    (@nested_core_slice_append 57541523965341613 5 2 705 nested_core_slice_0_0005
    (@nested_core_slice_append 57541523965341613 7 1 704 nested_core_slice_0_0007
    (@nested_core_slice_append 57541523965341613 8 2 702 nested_core_slice_0_0008
    (@nested_core_slice_append 57541523965341613 10 2 700 nested_core_slice_0_0010
    (@nested_core_slice_append 57541523965341613 12 4 696 nested_core_slice_0_0012
    (@nested_core_slice_append 57541523965341613 16 3 693 nested_core_slice_0_0016
    (@nested_core_slice_append 57541523965341613 19 4 689 nested_core_slice_0_0019
    (@nested_core_slice_append 57541523965341613 23 4 685 nested_core_slice_0_0023
    (@nested_core_slice_append 57541523965341613 27 4 681 nested_core_slice_0_0027
    (@nested_core_slice_append 57541523965341613 31 6 675 nested_core_slice_0_0031
    (@nested_core_slice_append 57541523965341613 37 10 665 nested_core_slice_0_0037
    (@nested_core_slice_append 57541523965341613 47 19 646 nested_core_slice_0_0047
    (@nested_core_slice_append 57541523965341613 66 57 589 nested_core_slice_0_0066
    (@nested_core_slice_append 57541523965341613 123 361 228 nested_core_slice_0_0123
    (@nested_core_slice_append 57541523965341613 484 2 226 nested_core_slice_0_0484
    (@nested_core_slice_append 57541523965341613 486 9 217 nested_core_slice_0_0486
    nested_core_slice_0_0495)))))))))))))))))))
  have hLength : (farSmallBinaryCoreMultiplierList 57541523965341613).length ≤ 712 := by decide +kernel
  rwa [List.drop_zero, List.take_of_length_le hLength] at h

private theorem nested_second_core_prefix :
    nestedCoreCheck 57541523968855453 ((farSmallBinaryCoreMultiplierList 57541523968855453).take 10) = true := by
  have h : nestedCoreCheck 57541523968855453
      (((farSmallBinaryCoreMultiplierList 57541523968855453).drop 0).take 10) = true :=
    (@nested_core_slice_append 57541523968855453 0 1 9 nested_core_slice_1_0000
    (@nested_core_slice_append 57541523968855453 1 2 7 nested_core_slice_1_0001
    (@nested_core_slice_append 57541523968855453 3 2 5 nested_core_slice_1_0003
    (@nested_core_slice_append 57541523968855453 5 2 3 nested_core_slice_1_0005
    nested_core_slice_1_0007))))
  rwa [List.drop_zero] at h

private theorem nested_second_core_extra :
    nestedSecondExtraCheck (farSmallBinaryCommonMultipliers.drop 10) = true := by
  have h : nestedSecondExtraCheck ((farSmallBinaryCommonMultipliers.drop 10).take 474) = true :=
    (@nested_second_extra_slice_append farSmallBinaryCommonMultipliers 10 7 467 nested_second_extra_slice_0010
    (@nested_second_extra_slice_append farSmallBinaryCommonMultipliers 17 8 459 nested_second_extra_slice_0017
    (@nested_second_extra_slice_append farSmallBinaryCommonMultipliers 25 11 448 nested_second_extra_slice_0025
    (@nested_second_extra_slice_append farSmallBinaryCommonMultipliers 36 22 426 nested_second_extra_slice_0036
    (@nested_second_extra_slice_append farSmallBinaryCommonMultipliers 58 87 339 nested_second_extra_slice_0058
    nested_second_extra_slice_0145)))))
  have hLength : (farSmallBinaryCommonMultipliers.drop 10).length ≤ 474 := by decide +kernel
  rwa [List.take_of_length_le hLength] at h

private theorem nested_second_core_own :
    nestedCoreCheck 57541523968855453 farSmallBinarySecondOnlyMultipliers = true := by
  have h : nestedCoreCheck 57541523968855453
      (((farSmallBinaryCoreMultiplierList 57541523968855453).drop 484).take 265) = true :=
    (@nested_core_slice_append 57541523968855453 484 3 262 nested_second_tail_slice_0484
    (@nested_core_slice_append 57541523968855453 487 5 257 nested_second_tail_slice_0487
    (@nested_core_slice_append 57541523968855453 492 34 223 nested_second_tail_slice_0492
    nested_second_tail_slice_0526)))
  have hLength : (farSmallBinaryCoreMultiplierList 57541523968855453).drop 484 =
      farSmallBinarySecondOnlyMultipliers := by
    have hCommon : farSmallBinaryCommonMultipliers.length = 484 := by decide +kernel
    have hPartner : (57541523968855453 : ℕ) ≠ 57541523965341613 := by decide
    rw [← hCommon, farSmallBinaryCoreMultiplierList, if_neg hPartner, List.drop_append_length]
  have hTailLength : farSmallBinarySecondOnlyMultipliers.length ≤ 265 := by decide +kernel
  rw [hLength, List.take_of_length_le hTailLength] at h
  exact h

private theorem nested_second_core :
    nestedCoreCheck 57541523968855453 (farSmallBinaryCoreMultiplierList 57541523968855453) = true := by
  have hShared : nestedCoreCheck 57541523965341613 (farSmallBinaryCommonMultipliers.drop 10) = true := by
    apply List.all_eq_true.mpr
    intro M hM
    apply List.all_eq_true.mp nested_first_core M
    have hBase : M ∈ farSmallBinaryCommonMultipliers := List.mem_of_mem_drop hM
    unfold farSmallBinaryCoreMultiplierList
    exact List.mem_append_left _ hBase
  have hSharedSecond := nested_second_check_of_first hShared nested_second_core_extra
  have hDrop : nestedCoreCheck 57541523968855453
      ((farSmallBinaryCoreMultiplierList 57541523968855453).drop 10) = true := by
    have hLen : 10 ≤ farSmallBinaryCommonMultipliers.length := by decide +kernel
    have hPartner : (57541523968855453 : ℕ) ≠ 57541523965341613 := by decide
    rw [farSmallBinaryCoreMultiplierList, if_neg hPartner, List.drop_append_of_le_length hLen]
    exact nestedCoreCheck_append hSharedSecond nested_second_core_own
  simpa only [List.take_append_drop] using nestedCoreCheck_append nested_second_core_prefix hDrop

/-- The nested predecessor check covers all core multipliers in either profile. -/
theorem nested_core_checks {b : ℕ} (hb : b ∈ partners) :
    nestedCoreCheck b (farSmallBinaryCoreMultiplierList b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact nested_first_core
  · exact nested_second_core

theorem nested_core_multiplier_counts :
    (farSmallBinaryCoreMultiplierList 57541523965341613).length = 712 ∧
    (farSmallBinaryCoreMultiplierList 57541523968855453).length = 749 := by
  decide +kernel

#print axioms nested_core_checks
#print axioms nested_core_multiplier_counts

end OMA.Erdos1052Z11FarShortElevenPrimeNested
