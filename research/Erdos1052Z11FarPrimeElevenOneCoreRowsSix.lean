import Erdos1052Z11FarPrimeElevenOneCoreRowsProduct

namespace OMA.Erdos1052Z11FarPrimeElevenOneCoreRowsSix

open OMA.Erdos1052Z11FarOneParentRowCheck (farOneParentMultiplierRows)
open OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck (farPrimeElevenOneParentRow all_rows_of_take_drop)
open OMA.Erdos1052Z11FarPrimeElevenOneCoreRowsProduct
  (farPrimeElevenOneParentRowWithLiteralProduct all_rows_of_literal_product)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

private theorem row_six_left_left :
    (((farOneParentMultiplierRows 1 6).take 6).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 6) = true := by
  decide +kernel

private theorem row_six_left_right :
    (((farOneParentMultiplierRows 1 6).take 6).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 6) = true := by
  decide +kernel

private theorem row_six_left :
    ((farOneParentMultiplierRows 1 6).take 6).all (farPrimeElevenOneParentRowWithLiteralProduct 6) = true :=
  all_rows_of_take_drop (k := 3) (rows := (farOneParentMultiplierRows 1 6).take 6)
    row_six_left_left row_six_left_right

private theorem row_six_right_left :
    (((farOneParentMultiplierRows 1 6).drop 6).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 6) = true := by
  decide +kernel

private theorem row_six_right_right_left :
    ((((farOneParentMultiplierRows 1 6).drop 6).drop 3).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 6) = true := by
  decide +kernel

private theorem row_six_right_right_right_left :
    (((((farOneParentMultiplierRows 1 6).drop 6).drop 3).drop 3).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 6) = true := by
  decide +kernel

private theorem row_six_right_right_right_right :
    (((((farOneParentMultiplierRows 1 6).drop 6).drop 3).drop 3).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 6) = true := by
  decide +kernel

private theorem row_six_right_right_right :
    ((((farOneParentMultiplierRows 1 6).drop 6).drop 3).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 6) = true :=
  all_rows_of_take_drop (k := 3) (rows := (((farOneParentMultiplierRows 1 6).drop 6).drop 3).drop 3)
    row_six_right_right_right_left row_six_right_right_right_right

private theorem row_six_right_right :
    (((farOneParentMultiplierRows 1 6).drop 6).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 6) = true :=
  all_rows_of_take_drop (k := 3) (rows := ((farOneParentMultiplierRows 1 6).drop 6).drop 3)
    row_six_right_right_left row_six_right_right_right

private theorem row_six_right :
    ((farOneParentMultiplierRows 1 6).drop 6).all (farPrimeElevenOneParentRowWithLiteralProduct 6) = true :=
  all_rows_of_take_drop (k := 3) (rows := (farOneParentMultiplierRows 1 6).drop 6)
    row_six_right_left row_six_right_right

private theorem row_six_literal :
    (farOneParentMultiplierRows 1 6).all (farPrimeElevenOneParentRowWithLiteralProduct 6) = true :=
  all_rows_of_take_drop (k := 6) (rows := farOneParentMultiplierRows 1 6)
    row_six_left row_six_right

theorem row_six :
    (farOneParentMultiplierRows 1 6).all (farPrimeElevenOneParentRow 6) = true :=
  all_rows_of_literal_product row_six_literal

#print axioms row_six

end OMA.Erdos1052Z11FarPrimeElevenOneCoreRowsSix
