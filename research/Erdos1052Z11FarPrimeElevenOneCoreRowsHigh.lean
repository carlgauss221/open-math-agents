import Erdos1052Z11FarPrimeElevenOneCoreRowsProduct

namespace OMA.Erdos1052Z11FarPrimeElevenOneCoreRowsHigh

open OMA.Erdos1052Z11FarOneParentRowCheck (farOneParentMultiplierRows)
open OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck (farPrimeElevenOneParentRow all_rows_of_take_drop)
open OMA.Erdos1052Z11FarPrimeElevenOneCoreRowsProduct
  (farPrimeElevenOneParentRowWithLiteralProduct all_rows_of_literal_product)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

private theorem row_at_08_left_left :
    (((farOneParentMultiplierRows 1 8).take 6).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 8) = true := by
  decide +kernel

private theorem row_at_08_left_right :
    (((farOneParentMultiplierRows 1 8).take 6).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 8) = true := by
  decide +kernel

private theorem row_at_08_left :
    ((farOneParentMultiplierRows 1 8).take 6).all (farPrimeElevenOneParentRowWithLiteralProduct 8) = true :=
  all_rows_of_take_drop (k := 3) (rows := (farOneParentMultiplierRows 1 8).take 6)
    row_at_08_left_left row_at_08_left_right

private theorem row_at_08_right_left :
    (((farOneParentMultiplierRows 1 8).drop 6).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 8) = true := by
  decide +kernel

private theorem row_at_08_right_right_left :
    ((((farOneParentMultiplierRows 1 8).drop 6).drop 3).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 8) = true := by
  decide +kernel

private theorem row_at_08_right_right_right :
    ((((farOneParentMultiplierRows 1 8).drop 6).drop 3).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 8) = true := by
  decide +kernel

private theorem row_at_08_right_right :
    (((farOneParentMultiplierRows 1 8).drop 6).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 8) = true :=
  all_rows_of_take_drop (k := 3) (rows := ((farOneParentMultiplierRows 1 8).drop 6).drop 3)
    row_at_08_right_right_left row_at_08_right_right_right

private theorem row_at_08_right :
    ((farOneParentMultiplierRows 1 8).drop 6).all (farPrimeElevenOneParentRowWithLiteralProduct 8) = true :=
  all_rows_of_take_drop (k := 3) (rows := (farOneParentMultiplierRows 1 8).drop 6)
    row_at_08_right_left row_at_08_right_right

private theorem row_at_08_literal :
    (farOneParentMultiplierRows 1 8).all (farPrimeElevenOneParentRowWithLiteralProduct 8) = true :=
  all_rows_of_take_drop (k := 6) (rows := farOneParentMultiplierRows 1 8)
    row_at_08_left row_at_08_right

theorem row_at_08 :
    (farOneParentMultiplierRows 1 8).all (farPrimeElevenOneParentRow 8) = true :=
  all_rows_of_literal_product row_at_08_literal

#print axioms row_at_08

private theorem row_at_10_left :
    ((farOneParentMultiplierRows 1 10).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 10) = true := by
  decide +kernel

private theorem row_at_10_right_left :
    (((farOneParentMultiplierRows 1 10).drop 3).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 10) = true := by
  decide +kernel

private theorem row_at_10_right_right_left :
    ((((farOneParentMultiplierRows 1 10).drop 3).drop 3).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 10) = true := by
  decide +kernel

private theorem row_at_10_right_right_right :
    ((((farOneParentMultiplierRows 1 10).drop 3).drop 3).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 10) = true := by
  decide +kernel

private theorem row_at_10_right_right :
    (((farOneParentMultiplierRows 1 10).drop 3).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 10) = true :=
  all_rows_of_take_drop (k := 3) (rows := ((farOneParentMultiplierRows 1 10).drop 3).drop 3)
    row_at_10_right_right_left row_at_10_right_right_right

private theorem row_at_10_right :
    ((farOneParentMultiplierRows 1 10).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 10) = true :=
  all_rows_of_take_drop (k := 3) (rows := (farOneParentMultiplierRows 1 10).drop 3)
    row_at_10_right_left row_at_10_right_right

private theorem row_at_10_literal :
    (farOneParentMultiplierRows 1 10).all (farPrimeElevenOneParentRowWithLiteralProduct 10) = true :=
  all_rows_of_take_drop (k := 3) (rows := farOneParentMultiplierRows 1 10)
    row_at_10_left row_at_10_right

theorem row_at_10 :
    (farOneParentMultiplierRows 1 10).all (farPrimeElevenOneParentRow 10) = true :=
  all_rows_of_literal_product row_at_10_literal

#print axioms row_at_10

private theorem row_at_12_left :
    ((farOneParentMultiplierRows 1 12).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 12) = true := by
  decide +kernel

private theorem row_at_12_right_left :
    (((farOneParentMultiplierRows 1 12).drop 3).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 12) = true := by
  decide +kernel

private theorem row_at_12_right_right_left :
    ((((farOneParentMultiplierRows 1 12).drop 3).drop 3).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 12) = true := by
  decide +kernel

private theorem row_at_12_right_right_right :
    ((((farOneParentMultiplierRows 1 12).drop 3).drop 3).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 12) = true := by
  decide +kernel

private theorem row_at_12_right_right :
    (((farOneParentMultiplierRows 1 12).drop 3).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 12) = true :=
  all_rows_of_take_drop (k := 3) (rows := ((farOneParentMultiplierRows 1 12).drop 3).drop 3)
    row_at_12_right_right_left row_at_12_right_right_right

private theorem row_at_12_right :
    ((farOneParentMultiplierRows 1 12).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 12) = true :=
  all_rows_of_take_drop (k := 3) (rows := (farOneParentMultiplierRows 1 12).drop 3)
    row_at_12_right_left row_at_12_right_right

private theorem row_at_12_literal :
    (farOneParentMultiplierRows 1 12).all (farPrimeElevenOneParentRowWithLiteralProduct 12) = true :=
  all_rows_of_take_drop (k := 3) (rows := farOneParentMultiplierRows 1 12)
    row_at_12_left row_at_12_right

theorem row_at_12 :
    (farOneParentMultiplierRows 1 12).all (farPrimeElevenOneParentRow 12) = true :=
  all_rows_of_literal_product row_at_12_literal

#print axioms row_at_12

private theorem row_at_14_left :
    ((farOneParentMultiplierRows 1 14).take 3).all (farPrimeElevenOneParentRowWithLiteralProduct 14) = true := by
  decide +kernel

private theorem row_at_14_right :
    ((farOneParentMultiplierRows 1 14).drop 3).all (farPrimeElevenOneParentRowWithLiteralProduct 14) = true := by
  decide +kernel

private theorem row_at_14_literal :
    (farOneParentMultiplierRows 1 14).all (farPrimeElevenOneParentRowWithLiteralProduct 14) = true :=
  all_rows_of_take_drop (k := 3) (rows := farOneParentMultiplierRows 1 14)
    row_at_14_left row_at_14_right

theorem row_at_14 :
    (farOneParentMultiplierRows 1 14).all (farPrimeElevenOneParentRow 14) = true :=
  all_rows_of_literal_product row_at_14_literal

#print axioms row_at_14

end OMA.Erdos1052Z11FarPrimeElevenOneCoreRowsHigh
