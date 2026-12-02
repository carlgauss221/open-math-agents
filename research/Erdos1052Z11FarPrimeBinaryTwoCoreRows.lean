import Erdos1052Z11FarPrimeBinarySuccessorCheck
import Erdos1052Z11FarPrimeElevenSuccessorCheck

namespace OMA.Erdos1052Z11FarPrimeBinaryTwoCoreRows

open OMA.Erdos1052Z11FarOneParentRowCheck (farOneParentMultiplierRows)
open OMA.Erdos1052Z11FarPrimeBinarySuccessorCheck (farPrimeBinaryOneParentRow)
open OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck (all_rows_of_take_drop)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def rows0 : List ℕ := farOneParentMultiplierRows 2 0

private theorem row_slice_0_00 : ((rows0.drop 0).take 8).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_08 : ((rows0.drop 8).take 4).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_12 : ((rows0.drop 12).take 3).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_15 : ((rows0.drop 15).take 3).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_18 : ((rows0.drop 18).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_19 : ((rows0.drop 19).take 3).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_22 : ((rows0.drop 22).take 3).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_25 : ((rows0.drop 25).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_26 : ((rows0.drop 26).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_27 : ((rows0.drop 27).take 3).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_30 : ((rows0.drop 30).take 3).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_33 : ((rows0.drop 33).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_34 : ((rows0.drop 34).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_35 : ((rows0.drop 35).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_36 : ((rows0.drop 36).take 3).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_39 : ((rows0.drop 39).take 2).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_41 : ((rows0.drop 41).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_42 : ((rows0.drop 42).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_43 : ((rows0.drop 43).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_44 : ((rows0.drop 44).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_45 : ((rows0.drop 45).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_46 : ((rows0.drop 46).take 2).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_48 : ((rows0.drop 48).take 3).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_51 : ((rows0.drop 51).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_52 : ((rows0.drop 52).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_53 : ((rows0.drop 53).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_54 : ((rows0.drop 54).take 1).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_slice_0_55 : (rows0.drop 55).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem rows_0_checked : (farOneParentMultiplierRows 2 0).all (farPrimeBinaryOneParentRow 0) = true := by
  have h54 : (rows0.drop 54).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 54)
      row_slice_0_54 (by simpa only [List.drop_drop] using row_slice_0_55)
  have h53 : (rows0.drop 53).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 53)
      row_slice_0_53 (by simpa only [List.drop_drop] using h54)
  have h52 : (rows0.drop 52).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 52)
      row_slice_0_52 (by simpa only [List.drop_drop] using h53)
  have h51 : (rows0.drop 51).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 51)
      row_slice_0_51 (by simpa only [List.drop_drop] using h52)
  have h48 : (rows0.drop 48).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 3) (rows := rows0.drop 48)
      row_slice_0_48 (by simpa only [List.drop_drop] using h51)
  have h46 : (rows0.drop 46).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 2) (rows := rows0.drop 46)
      row_slice_0_46 (by simpa only [List.drop_drop] using h48)
  have h45 : (rows0.drop 45).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 45)
      row_slice_0_45 (by simpa only [List.drop_drop] using h46)
  have h44 : (rows0.drop 44).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 44)
      row_slice_0_44 (by simpa only [List.drop_drop] using h45)
  have h43 : (rows0.drop 43).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 43)
      row_slice_0_43 (by simpa only [List.drop_drop] using h44)
  have h42 : (rows0.drop 42).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 42)
      row_slice_0_42 (by simpa only [List.drop_drop] using h43)
  have h41 : (rows0.drop 41).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 41)
      row_slice_0_41 (by simpa only [List.drop_drop] using h42)
  have h39 : (rows0.drop 39).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 2) (rows := rows0.drop 39)
      row_slice_0_39 (by simpa only [List.drop_drop] using h41)
  have h36 : (rows0.drop 36).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 3) (rows := rows0.drop 36)
      row_slice_0_36 (by simpa only [List.drop_drop] using h39)
  have h35 : (rows0.drop 35).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 35)
      row_slice_0_35 (by simpa only [List.drop_drop] using h36)
  have h34 : (rows0.drop 34).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 34)
      row_slice_0_34 (by simpa only [List.drop_drop] using h35)
  have h33 : (rows0.drop 33).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 33)
      row_slice_0_33 (by simpa only [List.drop_drop] using h34)
  have h30 : (rows0.drop 30).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 3) (rows := rows0.drop 30)
      row_slice_0_30 (by simpa only [List.drop_drop] using h33)
  have h27 : (rows0.drop 27).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 3) (rows := rows0.drop 27)
      row_slice_0_27 (by simpa only [List.drop_drop] using h30)
  have h26 : (rows0.drop 26).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 26)
      row_slice_0_26 (by simpa only [List.drop_drop] using h27)
  have h25 : (rows0.drop 25).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 25)
      row_slice_0_25 (by simpa only [List.drop_drop] using h26)
  have h22 : (rows0.drop 22).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 3) (rows := rows0.drop 22)
      row_slice_0_22 (by simpa only [List.drop_drop] using h25)
  have h19 : (rows0.drop 19).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 3) (rows := rows0.drop 19)
      row_slice_0_19 (by simpa only [List.drop_drop] using h22)
  have h18 : (rows0.drop 18).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 1) (rows := rows0.drop 18)
      row_slice_0_18 (by simpa only [List.drop_drop] using h19)
  have h15 : (rows0.drop 15).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 3) (rows := rows0.drop 15)
      row_slice_0_15 (by simpa only [List.drop_drop] using h18)
  have h12 : (rows0.drop 12).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 3) (rows := rows0.drop 12)
      row_slice_0_12 (by simpa only [List.drop_drop] using h15)
  have h08 : (rows0.drop 8).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 4) (rows := rows0.drop 8)
      row_slice_0_08 (by simpa only [List.drop_drop] using h12)
  have h00 : (rows0.drop 0).all (farPrimeBinaryOneParentRow 0) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 0)) (k := 8) (rows := rows0.drop 0)
      row_slice_0_00 (by simpa only [List.drop_drop] using h08)
  simpa only [List.drop_zero, rows0] using h00

private def rows2 : List ℕ := farOneParentMultiplierRows 2 2

private theorem row_slice_2_00 : ((rows2.drop 0).take 8).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_slice_2_08 : ((rows2.drop 8).take 7).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_slice_2_15 : ((rows2.drop 15).take 5).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_slice_2_20 : ((rows2.drop 20).take 3).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_slice_2_23 : ((rows2.drop 23).take 4).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_slice_2_27 : ((rows2.drop 27).take 3).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_slice_2_30 : ((rows2.drop 30).take 1).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_slice_2_31 : ((rows2.drop 31).take 4).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_slice_2_35 : ((rows2.drop 35).take 4).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_slice_2_39 : (rows2.drop 39).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem rows_2_checked : (farOneParentMultiplierRows 2 2).all (farPrimeBinaryOneParentRow 2) = true := by
  have h35 : (rows2.drop 35).all (farPrimeBinaryOneParentRow 2) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 2)) (k := 4) (rows := rows2.drop 35)
      row_slice_2_35 (by simpa only [List.drop_drop] using row_slice_2_39)
  have h31 : (rows2.drop 31).all (farPrimeBinaryOneParentRow 2) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 2)) (k := 4) (rows := rows2.drop 31)
      row_slice_2_31 (by simpa only [List.drop_drop] using h35)
  have h30 : (rows2.drop 30).all (farPrimeBinaryOneParentRow 2) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 2)) (k := 1) (rows := rows2.drop 30)
      row_slice_2_30 (by simpa only [List.drop_drop] using h31)
  have h27 : (rows2.drop 27).all (farPrimeBinaryOneParentRow 2) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 2)) (k := 3) (rows := rows2.drop 27)
      row_slice_2_27 (by simpa only [List.drop_drop] using h30)
  have h23 : (rows2.drop 23).all (farPrimeBinaryOneParentRow 2) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 2)) (k := 4) (rows := rows2.drop 23)
      row_slice_2_23 (by simpa only [List.drop_drop] using h27)
  have h20 : (rows2.drop 20).all (farPrimeBinaryOneParentRow 2) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 2)) (k := 3) (rows := rows2.drop 20)
      row_slice_2_20 (by simpa only [List.drop_drop] using h23)
  have h15 : (rows2.drop 15).all (farPrimeBinaryOneParentRow 2) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 2)) (k := 5) (rows := rows2.drop 15)
      row_slice_2_15 (by simpa only [List.drop_drop] using h20)
  have h08 : (rows2.drop 8).all (farPrimeBinaryOneParentRow 2) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 2)) (k := 7) (rows := rows2.drop 8)
      row_slice_2_08 (by simpa only [List.drop_drop] using h15)
  have h00 : (rows2.drop 0).all (farPrimeBinaryOneParentRow 2) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 2)) (k := 8) (rows := rows2.drop 0)
      row_slice_2_00 (by simpa only [List.drop_drop] using h08)
  simpa only [List.drop_zero, rows2] using h00

private def rows4 : List ℕ := farOneParentMultiplierRows 2 4

private theorem row_slice_4_00 : ((rows4.drop 0).take 8).all (farPrimeBinaryOneParentRow 4) = true := by
  decide +kernel

private theorem row_slice_4_08 : ((rows4.drop 8).take 8).all (farPrimeBinaryOneParentRow 4) = true := by
  decide +kernel

private theorem row_slice_4_16 : ((rows4.drop 16).take 8).all (farPrimeBinaryOneParentRow 4) = true := by
  decide +kernel

private theorem row_slice_4_24 : (rows4.drop 24).all (farPrimeBinaryOneParentRow 4) = true := by
  decide +kernel

private theorem rows_4_checked : (farOneParentMultiplierRows 2 4).all (farPrimeBinaryOneParentRow 4) = true := by
  have h16 : (rows4.drop 16).all (farPrimeBinaryOneParentRow 4) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 4)) (k := 8) (rows := rows4.drop 16)
      row_slice_4_16 (by simpa only [List.drop_drop] using row_slice_4_24)
  have h08 : (rows4.drop 8).all (farPrimeBinaryOneParentRow 4) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 4)) (k := 8) (rows := rows4.drop 8)
      row_slice_4_08 (by simpa only [List.drop_drop] using h16)
  have h00 : (rows4.drop 0).all (farPrimeBinaryOneParentRow 4) = true :=
    all_rows_of_take_drop (check := (farPrimeBinaryOneParentRow 4)) (k := 8) (rows := rows4.drop 0)
      row_slice_4_00 (by simpa only [List.drop_drop] using h08)
  simpa only [List.drop_zero, rows4] using h00

private def rows6 : List ℕ := farOneParentMultiplierRows 2 6

private theorem row_slice_6_00 : (rows6.drop 0).all (farPrimeBinaryOneParentRow 6) = true := by
  decide +kernel

private theorem rows_6_checked : (farOneParentMultiplierRows 2 6).all (farPrimeBinaryOneParentRow 6) = true := by
  simpa only [List.drop_zero, rows6] using row_slice_6_00

/-- The bounded rows with one earlier exterior and two core factors pass the binary seed check. -/
theorem far_prime_binary_rows_two_core {j : ℕ} (hj : j ≤ 6) (hjEven : j % 2 = 0) :
    (farOneParentMultiplierRows 2 j).all (farPrimeBinaryOneParentRow j) = true := by
  have hCases : j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6 := by omega
  rcases hCases with rfl | rfl | rfl | rfl
  · exact rows_0_checked
  · exact rows_2_checked
  · exact rows_4_checked
  · exact rows_6_checked

#print axioms far_prime_binary_rows_two_core

end OMA.Erdos1052Z11FarPrimeBinaryTwoCoreRows
