import Erdos1052Z11NineSingleElevenExtraOverlapCountPart00
import Erdos1052Z11NineSingleElevenExtraOverlapCountPart01
import Erdos1052Z11NineSingleElevenExtraOverlapCountPart02
import Erdos1052Z11NineSingleElevenExtraOverlapCountPart03
import Erdos1052Z11NineSingleElevenExtraOverlapCountPart04
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSingleElevenExtraOverlapCount

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearElevenSmallDivisorData
open OMA.Erdos1052Z11NearSingleElevenDirectOverlap (singleElevenDirectOverlap singleElevenIndexAllowed)
open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck (nearPrimeElevenIndexPass)
open OMA.Erdos1052Z11FarSingleElevenHighCounts (highOverlap highOverlapTest)
open OMA.Erdos1052Z11NineSingleElevenExtraPeriodicRows (elevenExtraIndexPass)
open OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountSupport
open OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart00
open OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart01
open OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart02
open OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart03
open OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountPart04

open private nearElevenSmallDivisorRowsLeftLeftLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftLeftRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftRightLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftRightRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeftRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightLeftLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightLeft from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightLeftRight from Erdos1052Z11NearElevenSmallDivisorData
open private nearElevenSmallDivisorRowsRightRight from Erdos1052Z11NearElevenSmallDivisorData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

private theorem count_zero_of_above {lo hi count : ℕ} (block : DivisorBlock lo hi count)
    (hLo : 124933 < lo) : extraOverlapCount singleOverlapTest block = 0 := by
  have hEmpty : block.rows.filter singleOverlapTest = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro row hRow hPass
    change (decide (191 ≤ row.1 ∧ row.1 ≤ 124933) && nearPrimeElevenIndexPass row.1) = true at hPass
    have hBounds : 191 ≤ row.1 ∧ row.1 ≤ 124933 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hPass).1
    exact (hLo.trans_le (block.checked row hRow).1).not_ge hBounds.2
  simp only [extraOverlapCount, hEmpty, List.filter_nil, List.length_nil]

private theorem countRightLeftRight : extraOverlapCount singleOverlapTest nearElevenSmallDivisorRowsRightLeftRight = 0 :=
  count_zero_of_above nearElevenSmallDivisorRowsRightLeftRight (by decide)

private theorem countRightRight : extraOverlapCount singleOverlapTest nearElevenSmallDivisorRowsRightRight = 0 :=
  count_zero_of_above nearElevenSmallDivisorRowsRightRight (by decide)

private theorem countLeftLeftLeft : extraOverlapCount singleOverlapTest nearElevenSmallDivisorRowsLeftLeftLeft = 343 :=
  join_extra_overlap_counts (base := singleOverlapTest) (parent := nearElevenSmallDivisorRowsLeftLeftLeft)
    (left := divisorRowsPart00) (right := divisorRowsPart01) (total := 343)
    (by decide) (by decide) rfl count00 count01 rfl

private theorem countLeftLeftRight : extraOverlapCount singleOverlapTest nearElevenSmallDivisorRowsLeftLeftRight = 363 :=
  join_extra_overlap_counts (base := singleOverlapTest) (parent := nearElevenSmallDivisorRowsLeftLeftRight)
    (left := divisorRowsPart02) (right := divisorRowsPart03) (total := 363)
    (by decide) (by decide) rfl count02 count03 rfl

private theorem countLeftLeft : extraOverlapCount singleOverlapTest nearElevenSmallDivisorRowsLeftLeft = 706 :=
  join_extra_overlap_counts (base := singleOverlapTest) (parent := nearElevenSmallDivisorRowsLeftLeft)
    (left := nearElevenSmallDivisorRowsLeftLeftLeft) (right := nearElevenSmallDivisorRowsLeftLeftRight) (total := 706)
    (by decide) (by decide) rfl countLeftLeftLeft countLeftLeftRight rfl

private theorem countLeftRightLeft : extraOverlapCount singleOverlapTest nearElevenSmallDivisorRowsLeftRightLeft = 328 :=
  join_extra_overlap_counts (base := singleOverlapTest) (parent := nearElevenSmallDivisorRowsLeftRightLeft)
    (left := divisorRowsPart04) (right := divisorRowsPart05) (total := 328)
    (by decide) (by decide) rfl count04 count05 rfl

private theorem countLeftRightRight : extraOverlapCount singleOverlapTest nearElevenSmallDivisorRowsLeftRightRight = 351 :=
  join_extra_overlap_counts (base := singleOverlapTest) (parent := nearElevenSmallDivisorRowsLeftRightRight)
    (left := divisorRowsPart06) (right := divisorRowsPart07) (total := 351)
    (by decide) (by decide) rfl count06 count07 rfl

private theorem countLeftRight : extraOverlapCount singleOverlapTest nearElevenSmallDivisorRowsLeftRight = 679 :=
  join_extra_overlap_counts (base := singleOverlapTest) (parent := nearElevenSmallDivisorRowsLeftRight)
    (left := nearElevenSmallDivisorRowsLeftRightLeft) (right := nearElevenSmallDivisorRowsLeftRightRight) (total := 679)
    (by decide) (by decide) rfl countLeftRightLeft countLeftRightRight rfl

private theorem countLeft : extraOverlapCount singleOverlapTest nearElevenSmallDivisorRowsLeft = 1385 :=
  join_extra_overlap_counts (base := singleOverlapTest) (parent := nearElevenSmallDivisorRowsLeft)
    (left := nearElevenSmallDivisorRowsLeftLeft) (right := nearElevenSmallDivisorRowsLeftRight) (total := 1385)
    (by decide) (by decide) rfl countLeftLeft countLeftRight rfl

private theorem countRightLeftLeft : extraOverlapCount singleOverlapTest nearElevenSmallDivisorRowsRightLeftLeft = 192 :=
  join_extra_overlap_counts (base := singleOverlapTest) (parent := nearElevenSmallDivisorRowsRightLeftLeft)
    (left := divisorRowsPart08) (right := divisorRowsPart09) (total := 192)
    (by decide) (by decide) rfl count08 count09 rfl

private theorem countRightLeft : extraOverlapCount singleOverlapTest nearElevenSmallDivisorRowsRightLeft = 192 :=
  join_extra_overlap_counts (base := singleOverlapTest) (parent := nearElevenSmallDivisorRowsRightLeft)
    (left := nearElevenSmallDivisorRowsRightLeftLeft) (right := nearElevenSmallDivisorRowsRightLeftRight) (total := 192)
    (by decide) (by decide) rfl countRightLeftLeft countRightLeftRight rfl

private theorem countRight : extraOverlapCount singleOverlapTest nearElevenSmallDivisorRowsRight = 192 :=
  join_extra_overlap_counts (base := singleOverlapTest) (parent := nearElevenSmallDivisorRowsRight)
    (left := nearElevenSmallDivisorRowsRightLeft) (right := nearElevenSmallDivisorRowsRightRight) (total := 192)
    (by decide) (by decide) rfl countRightLeft countRightRight rfl

private theorem countTotal : extraOverlapCount singleOverlapTest nearElevenSmallDivisorRows = 1577 :=
  join_extra_overlap_counts (base := singleOverlapTest) (parent := nearElevenSmallDivisorRows)
    (left := nearElevenSmallDivisorRowsLeft) (right := nearElevenSmallDivisorRowsRight) (total := 1577)
    (by decide) (by decide) rfl countLeft countRight rfl

private theorem countHighTotal : extraOverlapCount highOverlapTest nearElevenSmallDivisorRowsRightLeftLeft = 30 :=
  join_extra_overlap_counts (base := highOverlapTest) (parent := nearElevenSmallDivisorRowsRightLeftLeft)
    (left := divisorRowsPart08) (right := divisorRowsPart09) (total := 30)
    (by decide) (by decide) rfl high_count08 high_count09 rfl

/-- The direct-divisor overlap after the additional periodic tests. -/
theorem extra_eleven_overlap_length : (singleElevenDirectOverlap.filter elevenExtraIndexPass).length = 1577 :=
  extra_overlap_count_of_indices_eq singleElevenDirectOverlap singleOverlapTest
    nearElevenSmallDivisorRows rfl countTotal

/-- The part of the direct-divisor overlap above 121237 after the new tests. -/
theorem extra_eleven_high_overlap_length : (highOverlap.filter elevenExtraIndexPass).length = 30 :=
  extra_overlap_count_of_indices_eq highOverlap highOverlapTest
    nearElevenSmallDivisorRowsRightLeftLeft rfl countHighTotal

#print axioms extra_eleven_overlap_length
#print axioms extra_eleven_high_overlap_length

end OMA.Erdos1052Z11NineSingleElevenExtraOverlapCount
