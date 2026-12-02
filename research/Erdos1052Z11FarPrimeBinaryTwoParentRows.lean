import Erdos1052Z11FarPrimeBinarySuccessorCheck
import Erdos1052Z11FarPrimeElevenSuccessorCheck

namespace OMA.Erdos1052Z11FarPrimeBinaryTwoParentRows

open OMA.Erdos1052Z11FarTwoParentRowCheck (farTwoParentFirstCandidates)
open OMA.Erdos1052Z11FarPrimeBinarySuccessorCheck (farPrimeBinaryTwoParentRow)
open OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck (all_rows_of_take_drop)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def rows0 : List ℕ := farTwoParentFirstCandidates 0

private theorem row_slice_0_00 : ((rows0.drop 0).take 1).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_01 : ((rows0.drop 1).take 1).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_02 : ((rows0.drop 2).take 2).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_04 : ((rows0.drop 4).take 2).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_06 : ((rows0.drop 6).take 1).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_07 : ((rows0.drop 7).take 2).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_09 : ((rows0.drop 9).take 2).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_11 : ((rows0.drop 11).take 2).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_13 : ((rows0.drop 13).take 2).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_15 : ((rows0.drop 15).take 3).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_18 : ((rows0.drop 18).take 3).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_21 : ((rows0.drop 21).take 4).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_25 : ((rows0.drop 25).take 4).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_29 : ((rows0.drop 29).take 5).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_34 : ((rows0.drop 34).take 7).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_41 : ((rows0.drop 41).take 8).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_49 : (rows0.drop 49).all (farPrimeBinaryTwoParentRow 0) = true := by
  decide +kernel

private theorem rows_0_checked : (farTwoParentFirstCandidates 0).all (farPrimeBinaryTwoParentRow 0) = true := by
  have h41 : (rows0.drop 41).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 8) (rows := rows0.drop 41)
      row_slice_0_41 (by simpa only [List.drop_drop] using row_slice_0_49)
  have h34 : (rows0.drop 34).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 7) (rows := rows0.drop 34)
      row_slice_0_34 (by simpa only [List.drop_drop] using h41)
  have h29 : (rows0.drop 29).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 5) (rows := rows0.drop 29)
      row_slice_0_29 (by simpa only [List.drop_drop] using h34)
  have h25 : (rows0.drop 25).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 4) (rows := rows0.drop 25)
      row_slice_0_25 (by simpa only [List.drop_drop] using h29)
  have h21 : (rows0.drop 21).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 4) (rows := rows0.drop 21)
      row_slice_0_21 (by simpa only [List.drop_drop] using h25)
  have h18 : (rows0.drop 18).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 3) (rows := rows0.drop 18)
      row_slice_0_18 (by simpa only [List.drop_drop] using h21)
  have h15 : (rows0.drop 15).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 3) (rows := rows0.drop 15)
      row_slice_0_15 (by simpa only [List.drop_drop] using h18)
  have h13 : (rows0.drop 13).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 2) (rows := rows0.drop 13)
      row_slice_0_13 (by simpa only [List.drop_drop] using h15)
  have h11 : (rows0.drop 11).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 2) (rows := rows0.drop 11)
      row_slice_0_11 (by simpa only [List.drop_drop] using h13)
  have h09 : (rows0.drop 9).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 2) (rows := rows0.drop 9)
      row_slice_0_09 (by simpa only [List.drop_drop] using h11)
  have h07 : (rows0.drop 7).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 2) (rows := rows0.drop 7)
      row_slice_0_07 (by simpa only [List.drop_drop] using h09)
  have h06 : (rows0.drop 6).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 1) (rows := rows0.drop 6)
      row_slice_0_06 (by simpa only [List.drop_drop] using h07)
  have h04 : (rows0.drop 4).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 2) (rows := rows0.drop 4)
      row_slice_0_04 (by simpa only [List.drop_drop] using h06)
  have h02 : (rows0.drop 2).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 2) (rows := rows0.drop 2)
      row_slice_0_02 (by simpa only [List.drop_drop] using h04)
  have h01 : (rows0.drop 1).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 1) (rows := rows0.drop 1)
      row_slice_0_01 (by simpa only [List.drop_drop] using h02)
  have h00 : (rows0.drop 0).all (farPrimeBinaryTwoParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 0)) (k := 1) (rows := rows0.drop 0)
      row_slice_0_00 (by simpa only [List.drop_drop] using h01)
  simpa only [List.drop_zero, rows0] using h00

private def rows2 : List ℕ := farTwoParentFirstCandidates 2

private theorem row_slice_2_00 : ((rows2.drop 0).take 5).all (farPrimeBinaryTwoParentRow 2) = true := by
  decide +kernel

private theorem row_slice_2_05 : ((rows2.drop 5).take 7).all (farPrimeBinaryTwoParentRow 2) = true := by
  decide +kernel

private theorem row_slice_2_12 : ((rows2.drop 12).take 8).all (farPrimeBinaryTwoParentRow 2) = true := by
  decide +kernel

private theorem row_slice_2_20 : ((rows2.drop 20).take 8).all (farPrimeBinaryTwoParentRow 2) = true := by
  decide +kernel

private theorem row_slice_2_28 : (rows2.drop 28).all (farPrimeBinaryTwoParentRow 2) = true := by
  decide +kernel

private theorem rows_2_checked : (farTwoParentFirstCandidates 2).all (farPrimeBinaryTwoParentRow 2) = true := by
  have h20 : (rows2.drop 20).all (farPrimeBinaryTwoParentRow 2) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 2)) (k := 8) (rows := rows2.drop 20)
      row_slice_2_20 (by simpa only [List.drop_drop] using row_slice_2_28)
  have h12 : (rows2.drop 12).all (farPrimeBinaryTwoParentRow 2) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 2)) (k := 8) (rows := rows2.drop 12)
      row_slice_2_12 (by simpa only [List.drop_drop] using h20)
  have h05 : (rows2.drop 5).all (farPrimeBinaryTwoParentRow 2) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 2)) (k := 7) (rows := rows2.drop 5)
      row_slice_2_05 (by simpa only [List.drop_drop] using h12)
  have h00 : (rows2.drop 0).all (farPrimeBinaryTwoParentRow 2) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryTwoParentRow 2)) (k := 5) (rows := rows2.drop 0)
      row_slice_2_00 (by simpa only [List.drop_drop] using h05)
  simpa only [List.drop_zero, rows2] using h00

private def rows4 : List ℕ := farTwoParentFirstCandidates 4

private theorem row_slice_4_00 : (rows4.drop 0).all (farPrimeBinaryTwoParentRow 4) = true := by
  decide +kernel

private theorem rows_4_checked : (farTwoParentFirstCandidates 4).all (farPrimeBinaryTwoParentRow 4) = true := by
  simpa only [List.drop_zero, rows4] using row_slice_4_00

/-- The bounded rows with two earlier exteriors pass the binary seed check. -/
theorem far_prime_binary_rows_two_parent {j : ℕ} (hj : j ≤ 4) (hjEven : j % 2 = 0) :
    (farTwoParentFirstCandidates j).all (farPrimeBinaryTwoParentRow j) = true := by
  have hCases : j = 0 ∨ j = 2 ∨ j = 4 := by omega
  rcases hCases with rfl | rfl | rfl
  · exact rows_0_checked
  · exact rows_2_checked
  · exact rows_4_checked

#print axioms far_prime_binary_rows_two_parent

end OMA.Erdos1052Z11FarPrimeBinaryTwoParentRows
