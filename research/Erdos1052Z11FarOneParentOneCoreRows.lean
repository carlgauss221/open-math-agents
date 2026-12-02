import Erdos1052Z11FarOneParentRowCheck

namespace OMA.Erdos1052Z11FarOneParentOneCoreRows

open OMA.Erdos1052Z11FarOneParentRowCheck
  (farOneParentCheckRows farOneParentMultiplierRows check_rows_of_take_drop)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private theorem check_rows_of_drop_slices {j start count next : ℕ} {rows : List ℕ}
    (hNext : start + count = next)
    (hTake : farOneParentCheckRows j ((rows.drop start).take count) = true)
    (hTail : farOneParentCheckRows j (rows.drop next) = true) :
    farOneParentCheckRows j (rows.drop start) = true := by
  subst next
  exact check_rows_of_take_drop hTake (by simpa only [List.drop_drop] using hTail)

private theorem row_00_part_00 :
    farOneParentCheckRows 0 ((farOneParentMultiplierRows 1 0).take 5) = true := by
  decide +kernel

private theorem row_00_part_05 :
    farOneParentCheckRows 0 (((farOneParentMultiplierRows 1 0).drop 5).take 5) = true := by
  decide +kernel

private theorem row_00_part_10 :
    farOneParentCheckRows 0 (((farOneParentMultiplierRows 1 0).drop 10).take 5) = true := by
  decide +kernel

private theorem row_00_part_15 :
    farOneParentCheckRows 0 ((farOneParentMultiplierRows 1 0).drop 15) = true := by
  decide +kernel

private theorem row_00 :
    farOneParentCheckRows 0 (farOneParentMultiplierRows 1 0) = true :=
  check_rows_of_take_drop row_00_part_00
    (check_rows_of_drop_slices (start := 5) (count := 5) (next := 10)
      rfl row_00_part_05 (check_rows_of_drop_slices (start := 10) (count := 5) (next := 15)
      rfl row_00_part_10 row_00_part_15))

private theorem row_02_part_00 :
    farOneParentCheckRows 2 ((farOneParentMultiplierRows 1 2).take 5) = true := by
  decide +kernel

private theorem row_02_part_05 :
    farOneParentCheckRows 2 (((farOneParentMultiplierRows 1 2).drop 5).take 5) = true := by
  decide +kernel

private theorem row_02_part_10 :
    farOneParentCheckRows 2 (((farOneParentMultiplierRows 1 2).drop 10).take 5) = true := by
  decide +kernel

private theorem row_02_part_15 :
    farOneParentCheckRows 2 ((farOneParentMultiplierRows 1 2).drop 15) = true := by
  decide +kernel

private theorem row_02 :
    farOneParentCheckRows 2 (farOneParentMultiplierRows 1 2) = true :=
  check_rows_of_take_drop row_02_part_00
    (check_rows_of_drop_slices (start := 5) (count := 5) (next := 10)
      rfl row_02_part_05 (check_rows_of_drop_slices (start := 10) (count := 5) (next := 15)
      rfl row_02_part_10 row_02_part_15))

private theorem row_04_part_00 :
    farOneParentCheckRows 4 ((farOneParentMultiplierRows 1 4).take 5) = true := by
  decide +kernel

private theorem row_04_part_05 :
    farOneParentCheckRows 4 (((farOneParentMultiplierRows 1 4).drop 5).take 5) = true := by
  decide +kernel

private theorem row_04_part_10 :
    farOneParentCheckRows 4 (((farOneParentMultiplierRows 1 4).drop 10).take 5) = true := by
  decide +kernel

private theorem row_04_part_15 :
    farOneParentCheckRows 4 ((farOneParentMultiplierRows 1 4).drop 15) = true := by
  decide +kernel

private theorem row_04 :
    farOneParentCheckRows 4 (farOneParentMultiplierRows 1 4) = true :=
  check_rows_of_take_drop row_04_part_00
    (check_rows_of_drop_slices (start := 5) (count := 5) (next := 10)
      rfl row_04_part_05 (check_rows_of_drop_slices (start := 10) (count := 5) (next := 15)
      rfl row_04_part_10 row_04_part_15))

private theorem row_06_part_00 :
    farOneParentCheckRows 6 ((farOneParentMultiplierRows 1 6).take 5) = true := by
  decide +kernel

private theorem row_06_part_05 :
    farOneParentCheckRows 6 (((farOneParentMultiplierRows 1 6).drop 5).take 5) = true := by
  decide +kernel

private theorem row_06_part_10 :
    farOneParentCheckRows 6 (((farOneParentMultiplierRows 1 6).drop 10).take 5) = true := by
  decide +kernel

private theorem row_06_part_15 :
    farOneParentCheckRows 6 ((farOneParentMultiplierRows 1 6).drop 15) = true := by
  decide +kernel

private theorem row_06 :
    farOneParentCheckRows 6 (farOneParentMultiplierRows 1 6) = true :=
  check_rows_of_take_drop row_06_part_00
    (check_rows_of_drop_slices (start := 5) (count := 5) (next := 10)
      rfl row_06_part_05 (check_rows_of_drop_slices (start := 10) (count := 5) (next := 15)
      rfl row_06_part_10 row_06_part_15))

private theorem row_08_part_00 :
    farOneParentCheckRows 8 ((farOneParentMultiplierRows 1 8).take 5) = true := by
  decide +kernel

private theorem row_08_part_05 :
    farOneParentCheckRows 8 (((farOneParentMultiplierRows 1 8).drop 5).take 5) = true := by
  decide +kernel

private theorem row_08_part_10 :
    farOneParentCheckRows 8 ((farOneParentMultiplierRows 1 8).drop 10) = true := by
  decide +kernel

private theorem row_08 :
    farOneParentCheckRows 8 (farOneParentMultiplierRows 1 8) = true :=
  check_rows_of_take_drop row_08_part_00
    (check_rows_of_drop_slices (start := 5) (count := 5) (next := 10)
      rfl row_08_part_05 row_08_part_10)

private theorem row_10_part_00 :
    farOneParentCheckRows 10 ((farOneParentMultiplierRows 1 10).take 5) = true := by
  decide +kernel

private theorem row_10_part_05 :
    farOneParentCheckRows 10 (((farOneParentMultiplierRows 1 10).drop 5).take 5) = true := by
  decide +kernel

private theorem row_10_part_10 :
    farOneParentCheckRows 10 ((farOneParentMultiplierRows 1 10).drop 10) = true := by
  decide +kernel

private theorem row_10 :
    farOneParentCheckRows 10 (farOneParentMultiplierRows 1 10) = true :=
  check_rows_of_take_drop row_10_part_00
    (check_rows_of_drop_slices (start := 5) (count := 5) (next := 10)
      rfl row_10_part_05 row_10_part_10)

private theorem row_12_part_00 :
    farOneParentCheckRows 12 ((farOneParentMultiplierRows 1 12).take 5) = true := by
  decide +kernel

private theorem row_12_part_05 :
    farOneParentCheckRows 12 ((farOneParentMultiplierRows 1 12).drop 5) = true := by
  decide +kernel

private theorem row_12 :
    farOneParentCheckRows 12 (farOneParentMultiplierRows 1 12) = true :=
  check_rows_of_take_drop row_12_part_00
    row_12_part_05

private theorem row_14_part_00 :
    farOneParentCheckRows 14 ((farOneParentMultiplierRows 1 14).take 5) = true := by
  decide +kernel

private theorem row_14_part_05 :
    farOneParentCheckRows 14 ((farOneParentMultiplierRows 1 14).drop 5) = true := by
  decide +kernel

private theorem row_14 :
    farOneParentCheckRows 14 (farOneParentMultiplierRows 1 14) = true :=
  check_rows_of_take_drop row_14_part_00
    row_14_part_05

/-- Every even exponent through fourteen passes the one-core-factor rows. -/
theorem far_one_parent_rows_one_core {j : ℕ} (hj : j ≤ 14) (hjEven : j % 2 = 0) :
    farOneParentCheckRows j (farOneParentMultiplierRows 1 j) = true := by
  have hCases : j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 10 ∨ j = 12 ∨ j = 14 := by
    omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_00
  · exact row_02
  · exact row_04
  · exact row_06
  · exact row_08
  · exact row_10
  · exact row_12
  · exact row_14

#print axioms far_one_parent_rows_one_core

end OMA.Erdos1052Z11FarOneParentOneCoreRows
