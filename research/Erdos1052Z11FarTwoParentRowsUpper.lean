import Erdos1052Z11FarTwoParentRowCheck

namespace OMA.Erdos1052Z11FarTwoParentRowsUpper

open OMA.Erdos1052Z11FarTwoParentRowCheck
  (farTwoParentCheckRows farTwoParentFirstCandidates check_rows_of_take_drop)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private theorem check_rows_of_drop_slices {j start count next : ℕ} {rows : List ℕ}
    (hNext : start + count = next)
    (hTake : farTwoParentCheckRows j ((rows.drop start).take count) = true)
    (hTail : farTwoParentCheckRows j (rows.drop next) = true) :
    farTwoParentCheckRows j (rows.drop start) = true := by
  subst next
  exact check_rows_of_take_drop hTake (by simpa only [List.drop_drop] using hTail)

private theorem two_part_00 :
    farTwoParentCheckRows 2 ((farTwoParentFirstCandidates 2).take 3) = true := by
  decide +kernel

private theorem two_part_03 :
    farTwoParentCheckRows 2 (((farTwoParentFirstCandidates 2).drop 3).take 3) = true := by
  decide +kernel

private theorem two_part_06 :
    farTwoParentCheckRows 2 (((farTwoParentFirstCandidates 2).drop 6).take 3) = true := by
  decide +kernel

private theorem two_part_09 :
    farTwoParentCheckRows 2 (((farTwoParentFirstCandidates 2).drop 9).take 3) = true := by
  decide +kernel

private theorem two_part_12 :
    farTwoParentCheckRows 2 (((farTwoParentFirstCandidates 2).drop 12).take 3) = true := by
  decide +kernel

private theorem two_part_15 :
    farTwoParentCheckRows 2 (((farTwoParentFirstCandidates 2).drop 15).take 3) = true := by
  decide +kernel

private theorem two_part_18 :
    farTwoParentCheckRows 2 (((farTwoParentFirstCandidates 2).drop 18).take 3) = true := by
  decide +kernel

private theorem two_part_21 :
    farTwoParentCheckRows 2 (((farTwoParentFirstCandidates 2).drop 21).take 3) = true := by
  decide +kernel

private theorem two_part_24 :
    farTwoParentCheckRows 2 (((farTwoParentFirstCandidates 2).drop 24).take 3) = true := by
  decide +kernel

private theorem two_part_27 :
    farTwoParentCheckRows 2 (((farTwoParentFirstCandidates 2).drop 27).take 3) = true := by
  decide +kernel

private theorem two_tail_30 :
    farTwoParentCheckRows 2 ((farTwoParentFirstCandidates 2).drop 30) = true := by
  decide +kernel

private theorem two_tail_27 :
    farTwoParentCheckRows 2 ((farTwoParentFirstCandidates 2).drop 27) = true :=
  check_rows_of_drop_slices (start := 27) (count := 3) (next := 30)
    rfl two_part_27 two_tail_30

private theorem two_tail_24 :
    farTwoParentCheckRows 2 ((farTwoParentFirstCandidates 2).drop 24) = true :=
  check_rows_of_drop_slices (start := 24) (count := 3) (next := 27)
    rfl two_part_24 two_tail_27

private theorem two_tail_21 :
    farTwoParentCheckRows 2 ((farTwoParentFirstCandidates 2).drop 21) = true :=
  check_rows_of_drop_slices (start := 21) (count := 3) (next := 24)
    rfl two_part_21 two_tail_24

private theorem two_tail_18 :
    farTwoParentCheckRows 2 ((farTwoParentFirstCandidates 2).drop 18) = true :=
  check_rows_of_drop_slices (start := 18) (count := 3) (next := 21)
    rfl two_part_18 two_tail_21

private theorem two_tail_15 :
    farTwoParentCheckRows 2 ((farTwoParentFirstCandidates 2).drop 15) = true :=
  check_rows_of_drop_slices (start := 15) (count := 3) (next := 18)
    rfl two_part_15 two_tail_18

private theorem two_tail_12 :
    farTwoParentCheckRows 2 ((farTwoParentFirstCandidates 2).drop 12) = true :=
  check_rows_of_drop_slices (start := 12) (count := 3) (next := 15)
    rfl two_part_12 two_tail_15

private theorem two_tail_09 :
    farTwoParentCheckRows 2 ((farTwoParentFirstCandidates 2).drop 9) = true :=
  check_rows_of_drop_slices (start := 9) (count := 3) (next := 12)
    rfl two_part_09 two_tail_12

private theorem two_tail_06 :
    farTwoParentCheckRows 2 ((farTwoParentFirstCandidates 2).drop 6) = true :=
  check_rows_of_drop_slices (start := 6) (count := 3) (next := 9)
    rfl two_part_06 two_tail_09

private theorem two_tail_03 :
    farTwoParentCheckRows 2 ((farTwoParentFirstCandidates 2).drop 3) = true :=
  check_rows_of_drop_slices (start := 3) (count := 3) (next := 6)
    rfl two_part_03 two_tail_06

theorem far_two_parent_rows_two :
    farTwoParentCheckRows 2 (farTwoParentFirstCandidates 2) = true :=
  check_rows_of_take_drop two_part_00 two_tail_03

private theorem four_part_00 :
    farTwoParentCheckRows 4 ((farTwoParentFirstCandidates 4).take 2) = true := by
  decide +kernel

private theorem four_part_02 :
    farTwoParentCheckRows 4 (((farTwoParentFirstCandidates 4).drop 2).take 2) = true := by
  decide +kernel

private theorem four_part_04 :
    farTwoParentCheckRows 4 (((farTwoParentFirstCandidates 4).drop 4).take 2) = true := by
  decide +kernel

private theorem four_tail_06 :
    farTwoParentCheckRows 4 ((farTwoParentFirstCandidates 4).drop 6) = true := by
  decide +kernel

private theorem four_tail_04 :
    farTwoParentCheckRows 4 ((farTwoParentFirstCandidates 4).drop 4) = true :=
  check_rows_of_drop_slices (start := 4) (count := 2) (next := 6)
    rfl four_part_04 four_tail_06

private theorem four_tail_02 :
    farTwoParentCheckRows 4 ((farTwoParentFirstCandidates 4).drop 2) = true :=
  check_rows_of_drop_slices (start := 2) (count := 2) (next := 4)
    rfl four_part_02 four_tail_04

theorem far_two_parent_rows_four :
    farTwoParentCheckRows 4 (farTwoParentFirstCandidates 4) = true :=
  check_rows_of_take_drop four_part_00 four_tail_02

#print axioms far_two_parent_rows_two
#print axioms far_two_parent_rows_four

end OMA.Erdos1052Z11FarTwoParentRowsUpper
