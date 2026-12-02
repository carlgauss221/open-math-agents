import Erdos1052Z11FarPrimeElevenOneCoreRowsProduct

namespace OMA.Erdos1052Z11FarPrimeElevenOneCoreRowsFour

open OMA.Erdos1052Z11FarOneParentRowCheck (farOneParentMultiplierRows)
open OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck (farPrimeElevenOneParentRow all_rows_of_take_drop)
open OMA.Erdos1052Z11FarPrimeElevenOneCoreRowsProduct
  (farPrimeElevenOneParentRowWithLiteralProduct all_rows_of_literal_product)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

private theorem row_four_left_left :
    (((farOneParentMultiplierRows 1 4).take 6).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 4) = true := by
  decide +kernel

private theorem row_four_left_right :
    (((farOneParentMultiplierRows 1 4).take 6).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 4) = true := by
  decide +kernel

private theorem row_four_left :
    ((farOneParentMultiplierRows 1 4).take 6).all (farPrimeElevenOneParentRowWithLiteralProduct 4) = true :=
  all_rows_of_take_drop (k := 3) (rows := (farOneParentMultiplierRows 1 4).take 6)
    row_four_left_left row_four_left_right

private theorem row_four_right_left :
    (((farOneParentMultiplierRows 1 4).drop 6).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 4) = true := by
  decide +kernel

private theorem row_four_right_right_left :
    ((((farOneParentMultiplierRows 1 4).drop 6).drop 3).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 4) = true := by
  decide +kernel

private theorem row_four_right_right_right_left :
    (((((farOneParentMultiplierRows 1 4).drop 6).drop 3).drop 3).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 4) = true := by
  decide +kernel

private theorem row_four_right_right_right_right :
    (((((farOneParentMultiplierRows 1 4).drop 6).drop 3).drop 3).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 4) = true := by
  decide +kernel

private theorem row_four_right_right_right :
    ((((farOneParentMultiplierRows 1 4).drop 6).drop 3).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 4) = true :=
  all_rows_of_take_drop (k := 3) (rows := (((farOneParentMultiplierRows 1 4).drop 6).drop 3).drop 3)
    row_four_right_right_right_left row_four_right_right_right_right

private theorem row_four_right_right :
    (((farOneParentMultiplierRows 1 4).drop 6).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 4) = true :=
  all_rows_of_take_drop (k := 3) (rows := ((farOneParentMultiplierRows 1 4).drop 6).drop 3)
    row_four_right_right_left row_four_right_right_right

private theorem row_four_right :
    ((farOneParentMultiplierRows 1 4).drop 6).all (farPrimeElevenOneParentRowWithLiteralProduct 4) = true :=
  all_rows_of_take_drop (k := 3) (rows := (farOneParentMultiplierRows 1 4).drop 6)
    row_four_right_left row_four_right_right

private theorem row_four_literal :
    (farOneParentMultiplierRows 1 4).all (farPrimeElevenOneParentRowWithLiteralProduct 4) = true :=
  all_rows_of_take_drop (k := 6) (rows := farOneParentMultiplierRows 1 4)
    row_four_left row_four_right

theorem row_four :
    (farOneParentMultiplierRows 1 4).all (farPrimeElevenOneParentRow 4) = true :=
  all_rows_of_literal_product row_four_literal

#print axioms row_four

end OMA.Erdos1052Z11FarPrimeElevenOneCoreRowsFour
