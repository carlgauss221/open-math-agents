import Erdos1052Z11NineThreeBinaryEarlyFermatRows

namespace OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 40000

private def row0 : List (ℕ × Bool × ℕ) := [(25321, true, 433)]

private theorem row0_checked : row0.all earlyFermatRowCheck = true := by
  decide +kernel

private def row1 : List (ℕ × Bool × ℕ) := [(25793, true, 129793)]

private theorem row1_checked : row1.all earlyFermatRowCheck = true := by
  decide +kernel

private def row2 : List (ℕ × Bool × ℕ) := [(25801, true, 433)]

private theorem row2_checked : row2.all earlyFermatRowCheck = true := by
  decide +kernel

private def row3 : List (ℕ × Bool × ℕ) := [(25873, true, 577)]

private theorem row3_checked : row3.all earlyFermatRowCheck = true := by
  decide +kernel

private def row4 : List (ℕ × Bool × ℕ) := [(26041, true, 433)]

private theorem row4_checked : row4.all earlyFermatRowCheck = true := by
  decide +kernel

private def row5 : List (ℕ × Bool × ℕ) := [(26177, false, 223)]

private theorem row5_checked : row5.all earlyFermatRowCheck = true := by
  decide +kernel

private def row6 : List (ℕ × Bool × ℕ) := [(26731, false, 80191)]

private theorem row6_checked : row6.all earlyFermatRowCheck = true := by
  decide +kernel

private def row7 : List (ℕ × Bool × ℕ) := [(26993, true, 97)]

private theorem row7_checked : row7.all earlyFermatRowCheck = true := by
  decide +kernel

private theorem checkedThrough1 : (row0 ++ row1).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := row0) (right := row1)
    row0_checked row1_checked

private theorem checkedThrough2 : (row0 ++ row1 ++ row2).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := row0 ++ row1) (right := row2)
    checkedThrough1 row2_checked

private theorem checkedThrough3 : (row0 ++ row1 ++ row2 ++ row3).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := row0 ++ row1 ++ row2) (right := row3)
    checkedThrough2 row3_checked

private theorem checkedThrough4 : (row0 ++ row1 ++ row2 ++ row3 ++ row4).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := row0 ++ row1 ++ row2 ++ row3) (right := row4)
    checkedThrough3 row4_checked

private theorem checkedThrough5 : (row0 ++ row1 ++ row2 ++ row3 ++ row4 ++ row5).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := row0 ++ row1 ++ row2 ++ row3 ++ row4) (right := row5)
    checkedThrough4 row5_checked

private theorem checkedThrough6 : (row0 ++ row1 ++ row2 ++ row3 ++ row4 ++ row5 ++ row6).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := row0 ++ row1 ++ row2 ++ row3 ++ row4 ++ row5) (right := row6)
    checkedThrough5 row6_checked

private theorem checkedThrough7 : (row0 ++ row1 ++ row2 ++ row3 ++ row4 ++ row5 ++ row6 ++ row7).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := row0 ++ row1 ++ row2 ++ row3 ++ row4 ++ row5 ++ row6) (right := row7)
    checkedThrough6 row7_checked

def earlyFermatRowsPart07 : List (ℕ × Bool × ℕ) :=
  row0 ++ row1 ++ row2 ++ row3 ++ row4 ++ row5 ++ row6 ++ row7

theorem earlyFermatRowsPart07_checked : earlyFermatRowsPart07.all earlyFermatRowCheck = true :=
  checkedThrough7

#print axioms earlyFermatRowsPart07_checked

end OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows
