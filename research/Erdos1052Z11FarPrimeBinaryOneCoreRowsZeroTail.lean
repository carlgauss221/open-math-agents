import Erdos1052Z11FarPrimeBinarySuccessorCheck

namespace OMA.Erdos1052Z11FarPrimeBinaryOneCoreRowsZeroTail

open OMA.Erdos1052Z11FarOneParentRowCheck (farOneParentMultiplierRows)
open OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck (all_rows_of_take_drop)
open OMA.Erdos1052Z11FarPrimeBinarySuccessorCheck (farPrimeBinaryOneParentRow)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

private theorem row_zero_tail_left :
    (((farOneParentMultiplierRows 1 0).drop 9).take 3).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_zero_tail_right_left :
    ((((farOneParentMultiplierRows 1 0).drop 9).drop 3).take 3).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_zero_tail_right_right :
    ((((farOneParentMultiplierRows 1 0).drop 9).drop 3).drop 3).all (farPrimeBinaryOneParentRow 0) = true := by
  decide +kernel

private theorem row_zero_tail_right :
    (((farOneParentMultiplierRows 1 0).drop 9).drop 3).all (farPrimeBinaryOneParentRow 0) = true :=
  all_rows_of_take_drop (k := 3) (rows := ((farOneParentMultiplierRows 1 0).drop 9).drop 3)
    row_zero_tail_right_left row_zero_tail_right_right

theorem row_zero_tail :
    ((farOneParentMultiplierRows 1 0).drop 9).all (farPrimeBinaryOneParentRow 0) = true :=
  all_rows_of_take_drop (k := 3) (rows := (farOneParentMultiplierRows 1 0).drop 9)
    row_zero_tail_left row_zero_tail_right

#print axioms row_zero_tail

end OMA.Erdos1052Z11FarPrimeBinaryOneCoreRowsZeroTail
