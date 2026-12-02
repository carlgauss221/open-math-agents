import Erdos1052Z11FarOneParentRowCheck

namespace OMA.Erdos1052Z11FarOneParentTwoCoreRows

open OMA.Erdos1052Z11FarOneParentRowCheck
  (farOneParentCheckRows farOneParentMultiplierRows check_rows_of_take_drop)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def rows0 : List ℕ := farOneParentMultiplierRows 2 0

private theorem row_slice_0_00 : farOneParentCheckRows 0 ((rows0.drop 0).take 8) = true := by
  decide +kernel

private theorem row_slice_0_08 : farOneParentCheckRows 0 ((rows0.drop 8).take 8) = true := by
  decide +kernel

private theorem row_slice_0_16 : farOneParentCheckRows 0 ((rows0.drop 16).take 8) = true := by
  decide +kernel

private theorem row_slice_0_24 : farOneParentCheckRows 0 ((rows0.drop 24).take 7) = true := by
  decide +kernel

private theorem row_slice_0_31 : farOneParentCheckRows 0 ((rows0.drop 31).take 5) = true := by
  decide +kernel

private theorem row_slice_0_36 : farOneParentCheckRows 0 ((rows0.drop 36).take 7) = true := by
  decide +kernel

private theorem row_slice_0_43 : farOneParentCheckRows 0 ((rows0.drop 43).take 3) = true := by
  decide +kernel

private theorem row_slice_0_46 : farOneParentCheckRows 0 ((rows0.drop 46).take 7) = true := by
  decide +kernel

private theorem row_slice_0_53 : farOneParentCheckRows 0 (rows0.drop 53) = true := by
  decide +kernel

private theorem rows_0_checked : farOneParentCheckRows 0 (farOneParentMultiplierRows 2 0) = true := by
  have h46 : farOneParentCheckRows 0 (rows0.drop 46) = true :=
    check_rows_of_take_drop (j := 0) (k := 7) (rows := rows0.drop 46) row_slice_0_46
      (by simpa only [List.drop_drop] using row_slice_0_53)
  have h43 : farOneParentCheckRows 0 (rows0.drop 43) = true :=
    check_rows_of_take_drop (j := 0) (k := 3) (rows := rows0.drop 43) row_slice_0_43
      (by simpa only [List.drop_drop] using h46)
  have h36 : farOneParentCheckRows 0 (rows0.drop 36) = true :=
    check_rows_of_take_drop (j := 0) (k := 7) (rows := rows0.drop 36) row_slice_0_36
      (by simpa only [List.drop_drop] using h43)
  have h31 : farOneParentCheckRows 0 (rows0.drop 31) = true :=
    check_rows_of_take_drop (j := 0) (k := 5) (rows := rows0.drop 31) row_slice_0_31
      (by simpa only [List.drop_drop] using h36)
  have h24 : farOneParentCheckRows 0 (rows0.drop 24) = true :=
    check_rows_of_take_drop (j := 0) (k := 7) (rows := rows0.drop 24) row_slice_0_24
      (by simpa only [List.drop_drop] using h31)
  have h16 : farOneParentCheckRows 0 (rows0.drop 16) = true :=
    check_rows_of_take_drop (j := 0) (k := 8) (rows := rows0.drop 16) row_slice_0_16
      (by simpa only [List.drop_drop] using h24)
  have h08 : farOneParentCheckRows 0 (rows0.drop 8) = true :=
    check_rows_of_take_drop (j := 0) (k := 8) (rows := rows0.drop 8) row_slice_0_08
      (by simpa only [List.drop_drop] using h16)
  have h00 : farOneParentCheckRows 0 (rows0.drop 0) = true :=
    check_rows_of_take_drop (j := 0) (k := 8) (rows := rows0.drop 0) row_slice_0_00
      (by simpa only [List.drop_drop] using h08)
  simpa only [List.drop_zero, rows0] using h00

private def rows2 : List ℕ := farOneParentMultiplierRows 2 2

private theorem row_slice_2_00 : farOneParentCheckRows 2 ((rows2.drop 0).take 8) = true := by
  decide +kernel

private theorem row_slice_2_08 : farOneParentCheckRows 2 ((rows2.drop 8).take 8) = true := by
  decide +kernel

private theorem row_slice_2_16 : farOneParentCheckRows 2 ((rows2.drop 16).take 8) = true := by
  decide +kernel

private theorem row_slice_2_24 : farOneParentCheckRows 2 ((rows2.drop 24).take 8) = true := by
  decide +kernel

private theorem row_slice_2_32 : farOneParentCheckRows 2 ((rows2.drop 32).take 8) = true := by
  decide +kernel

private theorem row_slice_2_40 : farOneParentCheckRows 2 (rows2.drop 40) = true := by
  decide +kernel

private theorem rows_2_checked : farOneParentCheckRows 2 (farOneParentMultiplierRows 2 2) = true := by
  have h32 : farOneParentCheckRows 2 (rows2.drop 32) = true :=
    check_rows_of_take_drop (j := 2) (k := 8) (rows := rows2.drop 32) row_slice_2_32
      (by simpa only [List.drop_drop] using row_slice_2_40)
  have h24 : farOneParentCheckRows 2 (rows2.drop 24) = true :=
    check_rows_of_take_drop (j := 2) (k := 8) (rows := rows2.drop 24) row_slice_2_24
      (by simpa only [List.drop_drop] using h32)
  have h16 : farOneParentCheckRows 2 (rows2.drop 16) = true :=
    check_rows_of_take_drop (j := 2) (k := 8) (rows := rows2.drop 16) row_slice_2_16
      (by simpa only [List.drop_drop] using h24)
  have h08 : farOneParentCheckRows 2 (rows2.drop 8) = true :=
    check_rows_of_take_drop (j := 2) (k := 8) (rows := rows2.drop 8) row_slice_2_08
      (by simpa only [List.drop_drop] using h16)
  have h00 : farOneParentCheckRows 2 (rows2.drop 0) = true :=
    check_rows_of_take_drop (j := 2) (k := 8) (rows := rows2.drop 0) row_slice_2_00
      (by simpa only [List.drop_drop] using h08)
  simpa only [List.drop_zero, rows2] using h00

private def rows4 : List ℕ := farOneParentMultiplierRows 2 4

private theorem row_slice_4_00 : farOneParentCheckRows 4 ((rows4.drop 0).take 8) = true := by
  decide +kernel

private theorem row_slice_4_08 : farOneParentCheckRows 4 ((rows4.drop 8).take 8) = true := by
  decide +kernel

private theorem row_slice_4_16 : farOneParentCheckRows 4 ((rows4.drop 16).take 8) = true := by
  decide +kernel

private theorem row_slice_4_24 : farOneParentCheckRows 4 (rows4.drop 24) = true := by
  decide +kernel

private theorem rows_4_checked : farOneParentCheckRows 4 (farOneParentMultiplierRows 2 4) = true := by
  have h16 : farOneParentCheckRows 4 (rows4.drop 16) = true :=
    check_rows_of_take_drop (j := 4) (k := 8) (rows := rows4.drop 16) row_slice_4_16
      (by simpa only [List.drop_drop] using row_slice_4_24)
  have h08 : farOneParentCheckRows 4 (rows4.drop 8) = true :=
    check_rows_of_take_drop (j := 4) (k := 8) (rows := rows4.drop 8) row_slice_4_08
      (by simpa only [List.drop_drop] using h16)
  have h00 : farOneParentCheckRows 4 (rows4.drop 0) = true :=
    check_rows_of_take_drop (j := 4) (k := 8) (rows := rows4.drop 0) row_slice_4_00
      (by simpa only [List.drop_drop] using h08)
  simpa only [List.drop_zero, rows4] using h00

private def rows6 : List ℕ := farOneParentMultiplierRows 2 6

private theorem row_slice_6_00 : farOneParentCheckRows 6 (rows6.drop 0) = true := by
  decide +kernel

private theorem rows_6_checked : farOneParentCheckRows 6 (farOneParentMultiplierRows 2 6) = true := by
  simpa only [List.drop_zero, rows6] using row_slice_6_00

/-- All fitting successors with one earlier exterior and two core factors pass the check. -/
theorem far_one_parent_rows_two_core {j : ℕ} (hj : j ≤ 6) (hjEven : j % 2 = 0) :
    farOneParentCheckRows j (farOneParentMultiplierRows 2 j) = true := by
  have hCases : j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6 := by omega
  rcases hCases with rfl | rfl | rfl | rfl
  · exact rows_0_checked
  · exact rows_2_checked
  · exact rows_4_checked
  · exact rows_6_checked

#print axioms far_one_parent_rows_two_core

end OMA.Erdos1052Z11FarOneParentTwoCoreRows
