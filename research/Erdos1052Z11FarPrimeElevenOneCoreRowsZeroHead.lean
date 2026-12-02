import Erdos1052Z11FarPrimeElevenOneCoreRowsProduct

namespace OMA.Erdos1052Z11FarPrimeElevenOneCoreRowsZeroHead

open OMA.Erdos1052Z11FarOneParentRowCheck (farOneParentMultiplierRows)
open OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck (farPrimeElevenOneParentRow all_rows_of_take_drop)
open OMA.Erdos1052Z11FarPrimeElevenOneCoreRowsProduct
  (farPrimeElevenOneParentRowWithLiteralProduct all_rows_of_literal_product)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

private theorem row_zero_head_left :
    (((farOneParentMultiplierRows 1 0).take 9).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 0) = true := by
  decide +kernel

private theorem row_zero_head_right_left :
    ((((farOneParentMultiplierRows 1 0).take 9).drop 3).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 0) = true := by
  decide +kernel

private theorem row_zero_head_right_right :
    ((((farOneParentMultiplierRows 1 0).take 9).drop 3).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 0) = true := by
  decide +kernel

private theorem row_zero_head_right :
    (((farOneParentMultiplierRows 1 0).take 9).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 0) = true :=
  all_rows_of_take_drop (k := 3) (rows := ((farOneParentMultiplierRows 1 0).take 9).drop 3)
    row_zero_head_right_left row_zero_head_right_right

private theorem row_zero_head_literal :
    ((farOneParentMultiplierRows 1 0).take 9).all (farPrimeElevenOneParentRowWithLiteralProduct 0) = true :=
  all_rows_of_take_drop (k := 3) (rows := (farOneParentMultiplierRows 1 0).take 9)
    row_zero_head_left row_zero_head_right

theorem row_zero_head :
    ((farOneParentMultiplierRows 1 0).take 9).all (farPrimeElevenOneParentRow 0) = true :=
  all_rows_of_literal_product row_zero_head_literal

#print axioms row_zero_head

end OMA.Erdos1052Z11FarPrimeElevenOneCoreRowsZeroHead
