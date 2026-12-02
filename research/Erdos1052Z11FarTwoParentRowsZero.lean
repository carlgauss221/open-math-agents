import Erdos1052Z11FarTwoParentRowCheck

namespace OMA.Erdos1052Z11FarTwoParentRowsZero

open OMA.Erdos1052Z11FarTwoParentRowCheck
  (farTwoParentCheckRows farTwoParentFirstCandidates check_rows_of_take_drop)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private def rows : List ℕ := farTwoParentFirstCandidates 0

private theorem row_slice_00 : farTwoParentCheckRows 0 ((rows.drop 0).take 1) = true := by
  decide +kernel

private theorem row_slice_01 : farTwoParentCheckRows 0 ((rows.drop 1).take 1) = true := by
  decide +kernel

private theorem row_slice_02 : farTwoParentCheckRows 0 ((rows.drop 2).take 1) = true := by
  decide +kernel

private theorem row_slice_03 : farTwoParentCheckRows 0 ((rows.drop 3).take 1) = true := by
  decide +kernel

private theorem row_slice_04 : farTwoParentCheckRows 0 ((rows.drop 4).take 1) = true := by
  decide +kernel

private theorem row_slice_05 : farTwoParentCheckRows 0 ((rows.drop 5).take 1) = true := by
  decide +kernel

private theorem row_slice_06 : farTwoParentCheckRows 0 ((rows.drop 6).take 1) = true := by
  decide +kernel

private theorem row_slice_07 : farTwoParentCheckRows 0 ((rows.drop 7).take 1) = true := by
  decide +kernel

private theorem row_slice_08 : farTwoParentCheckRows 0 ((rows.drop 8).take 1) = true := by
  decide +kernel

private theorem row_slice_09 : farTwoParentCheckRows 0 ((rows.drop 9).take 1) = true := by
  decide +kernel

private theorem row_slice_10 : farTwoParentCheckRows 0 ((rows.drop 10).take 1) = true := by
  decide +kernel

private theorem row_slice_11 : farTwoParentCheckRows 0 ((rows.drop 11).take 1) = true := by
  decide +kernel

private theorem row_slice_12 : farTwoParentCheckRows 0 ((rows.drop 12).take 1) = true := by
  decide +kernel

private theorem row_slice_13 : farTwoParentCheckRows 0 ((rows.drop 13).take 1) = true := by
  decide +kernel

private theorem row_slice_14 : farTwoParentCheckRows 0 ((rows.drop 14).take 1) = true := by
  decide +kernel

private theorem row_slice_15 : farTwoParentCheckRows 0 ((rows.drop 15).take 1) = true := by
  decide +kernel

private theorem row_slice_16 : farTwoParentCheckRows 0 ((rows.drop 16).take 1) = true := by
  decide +kernel

private theorem row_slice_17 : farTwoParentCheckRows 0 ((rows.drop 17).take 1) = true := by
  decide +kernel

private theorem row_slice_18 : farTwoParentCheckRows 0 ((rows.drop 18).take 2) = true := by
  decide +kernel

private theorem row_slice_20 : farTwoParentCheckRows 0 ((rows.drop 20).take 2) = true := by
  decide +kernel

private theorem row_slice_22 : farTwoParentCheckRows 0 ((rows.drop 22).take 2) = true := by
  decide +kernel

private theorem row_slice_24 : farTwoParentCheckRows 0 ((rows.drop 24).take 2) = true := by
  decide +kernel

private theorem row_slice_26 : farTwoParentCheckRows 0 ((rows.drop 26).take 2) = true := by
  decide +kernel

private theorem row_slice_28 : farTwoParentCheckRows 0 ((rows.drop 28).take 2) = true := by
  decide +kernel

private theorem row_slice_30 : farTwoParentCheckRows 0 ((rows.drop 30).take 2) = true := by
  decide +kernel

private theorem row_slice_32 : farTwoParentCheckRows 0 ((rows.drop 32).take 3) = true := by
  decide +kernel

private theorem row_slice_35 : farTwoParentCheckRows 0 ((rows.drop 35).take 3) = true := by
  decide +kernel

private theorem row_slice_38 : farTwoParentCheckRows 0 ((rows.drop 38).take 5) = true := by
  decide +kernel

private theorem row_slice_43 : farTwoParentCheckRows 0 ((rows.drop 43).take 8) = true := by
  decide +kernel

private theorem row_slice_51 : farTwoParentCheckRows 0 (rows.drop 51) = true := by
  decide +kernel

/-- At zero eleven-adic weight, all fitting two-parent successors pass the check. -/
theorem far_two_parent_rows_zero : farTwoParentCheckRows 0 (farTwoParentFirstCandidates 0) = true := by
  have h43 : farTwoParentCheckRows 0 (rows.drop 43) = true :=
    check_rows_of_take_drop (j := 0) (k := 8) (rows := rows.drop 43) row_slice_43
      (by simpa only [List.drop_drop] using row_slice_51)
  have h38 : farTwoParentCheckRows 0 (rows.drop 38) = true :=
    check_rows_of_take_drop (j := 0) (k := 5) (rows := rows.drop 38) row_slice_38
      (by simpa only [List.drop_drop] using h43)
  have h35 : farTwoParentCheckRows 0 (rows.drop 35) = true :=
    check_rows_of_take_drop (j := 0) (k := 3) (rows := rows.drop 35) row_slice_35
      (by simpa only [List.drop_drop] using h38)
  have h32 : farTwoParentCheckRows 0 (rows.drop 32) = true :=
    check_rows_of_take_drop (j := 0) (k := 3) (rows := rows.drop 32) row_slice_32
      (by simpa only [List.drop_drop] using h35)
  have h30 : farTwoParentCheckRows 0 (rows.drop 30) = true :=
    check_rows_of_take_drop (j := 0) (k := 2) (rows := rows.drop 30) row_slice_30
      (by simpa only [List.drop_drop] using h32)
  have h28 : farTwoParentCheckRows 0 (rows.drop 28) = true :=
    check_rows_of_take_drop (j := 0) (k := 2) (rows := rows.drop 28) row_slice_28
      (by simpa only [List.drop_drop] using h30)
  have h26 : farTwoParentCheckRows 0 (rows.drop 26) = true :=
    check_rows_of_take_drop (j := 0) (k := 2) (rows := rows.drop 26) row_slice_26
      (by simpa only [List.drop_drop] using h28)
  have h24 : farTwoParentCheckRows 0 (rows.drop 24) = true :=
    check_rows_of_take_drop (j := 0) (k := 2) (rows := rows.drop 24) row_slice_24
      (by simpa only [List.drop_drop] using h26)
  have h22 : farTwoParentCheckRows 0 (rows.drop 22) = true :=
    check_rows_of_take_drop (j := 0) (k := 2) (rows := rows.drop 22) row_slice_22
      (by simpa only [List.drop_drop] using h24)
  have h20 : farTwoParentCheckRows 0 (rows.drop 20) = true :=
    check_rows_of_take_drop (j := 0) (k := 2) (rows := rows.drop 20) row_slice_20
      (by simpa only [List.drop_drop] using h22)
  have h18 : farTwoParentCheckRows 0 (rows.drop 18) = true :=
    check_rows_of_take_drop (j := 0) (k := 2) (rows := rows.drop 18) row_slice_18
      (by simpa only [List.drop_drop] using h20)
  have h17 : farTwoParentCheckRows 0 (rows.drop 17) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 17) row_slice_17
      (by simpa only [List.drop_drop] using h18)
  have h16 : farTwoParentCheckRows 0 (rows.drop 16) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 16) row_slice_16
      (by simpa only [List.drop_drop] using h17)
  have h15 : farTwoParentCheckRows 0 (rows.drop 15) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 15) row_slice_15
      (by simpa only [List.drop_drop] using h16)
  have h14 : farTwoParentCheckRows 0 (rows.drop 14) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 14) row_slice_14
      (by simpa only [List.drop_drop] using h15)
  have h13 : farTwoParentCheckRows 0 (rows.drop 13) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 13) row_slice_13
      (by simpa only [List.drop_drop] using h14)
  have h12 : farTwoParentCheckRows 0 (rows.drop 12) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 12) row_slice_12
      (by simpa only [List.drop_drop] using h13)
  have h11 : farTwoParentCheckRows 0 (rows.drop 11) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 11) row_slice_11
      (by simpa only [List.drop_drop] using h12)
  have h10 : farTwoParentCheckRows 0 (rows.drop 10) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 10) row_slice_10
      (by simpa only [List.drop_drop] using h11)
  have h09 : farTwoParentCheckRows 0 (rows.drop 9) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 9) row_slice_09
      (by simpa only [List.drop_drop] using h10)
  have h08 : farTwoParentCheckRows 0 (rows.drop 8) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 8) row_slice_08
      (by simpa only [List.drop_drop] using h09)
  have h07 : farTwoParentCheckRows 0 (rows.drop 7) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 7) row_slice_07
      (by simpa only [List.drop_drop] using h08)
  have h06 : farTwoParentCheckRows 0 (rows.drop 6) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 6) row_slice_06
      (by simpa only [List.drop_drop] using h07)
  have h05 : farTwoParentCheckRows 0 (rows.drop 5) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 5) row_slice_05
      (by simpa only [List.drop_drop] using h06)
  have h04 : farTwoParentCheckRows 0 (rows.drop 4) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 4) row_slice_04
      (by simpa only [List.drop_drop] using h05)
  have h03 : farTwoParentCheckRows 0 (rows.drop 3) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 3) row_slice_03
      (by simpa only [List.drop_drop] using h04)
  have h02 : farTwoParentCheckRows 0 (rows.drop 2) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 2) row_slice_02
      (by simpa only [List.drop_drop] using h03)
  have h01 : farTwoParentCheckRows 0 (rows.drop 1) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 1) row_slice_01
      (by simpa only [List.drop_drop] using h02)
  have h00 : farTwoParentCheckRows 0 (rows.drop 0) = true :=
    check_rows_of_take_drop (j := 0) (k := 1) (rows := rows.drop 0) row_slice_00
      (by simpa only [List.drop_drop] using h01)
  simpa only [List.drop_zero, rows] using h00

#print axioms far_two_parent_rows_zero

end OMA.Erdos1052Z11FarTwoParentRowsZero
