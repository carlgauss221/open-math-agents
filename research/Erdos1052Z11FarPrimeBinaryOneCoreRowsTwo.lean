import Erdos1052Z11FarPrimeBinarySuccessorCheck

namespace OMA.Erdos1052Z11FarPrimeBinaryOneCoreRowsTwo

open OMA.Erdos1052Z11FarOneParentRowCheck (farOneParentMultiplierRows)
open OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck (all_rows_of_take_drop)
open OMA.Erdos1052Z11FarPrimeBinarySuccessorCheck (farPrimeBinaryOneParentRow)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

private theorem row_two_left_left :
    (((farOneParentMultiplierRows 1 2).take 6).take 3).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_two_left_right :
    (((farOneParentMultiplierRows 1 2).take 6).drop 3).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_two_left :
    ((farOneParentMultiplierRows 1 2).take 6).all (farPrimeBinaryOneParentRow 2) = true :=
  all_rows_of_take_drop (k := 3) (rows := (farOneParentMultiplierRows 1 2).take 6)
    row_two_left_left row_two_left_right

private theorem row_two_right_left :
    (((farOneParentMultiplierRows 1 2).drop 6).take 3).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_two_right_right_left :
    ((((farOneParentMultiplierRows 1 2).drop 6).drop 3).take 3).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_two_right_right_right_left :
    (((((farOneParentMultiplierRows 1 2).drop 6).drop 3).drop 3).take 3).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_two_right_right_right_right :
    (((((farOneParentMultiplierRows 1 2).drop 6).drop 3).drop 3).drop 3).all (farPrimeBinaryOneParentRow 2) = true := by
  decide +kernel

private theorem row_two_right_right_right :
    ((((farOneParentMultiplierRows 1 2).drop 6).drop 3).drop 3).all (farPrimeBinaryOneParentRow 2) = true :=
  all_rows_of_take_drop (k := 3) (rows := (((farOneParentMultiplierRows 1 2).drop 6).drop 3).drop 3)
    row_two_right_right_right_left row_two_right_right_right_right

private theorem row_two_right_right :
    (((farOneParentMultiplierRows 1 2).drop 6).drop 3).all (farPrimeBinaryOneParentRow 2) = true :=
  all_rows_of_take_drop (k := 3) (rows := ((farOneParentMultiplierRows 1 2).drop 6).drop 3)
    row_two_right_right_left row_two_right_right_right

private theorem row_two_right :
    ((farOneParentMultiplierRows 1 2).drop 6).all (farPrimeBinaryOneParentRow 2) = true :=
  all_rows_of_take_drop (k := 3) (rows := (farOneParentMultiplierRows 1 2).drop 6)
    row_two_right_left row_two_right_right

theorem row_two :
    (farOneParentMultiplierRows 1 2).all (farPrimeBinaryOneParentRow 2) = true :=
  all_rows_of_take_drop (k := 6) (rows := farOneParentMultiplierRows 1 2)
    row_two_left row_two_right

#print axioms row_two

end OMA.Erdos1052Z11FarPrimeBinaryOneCoreRowsTwo
