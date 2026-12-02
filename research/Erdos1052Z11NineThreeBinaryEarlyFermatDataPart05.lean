import Erdos1052Z11NineThreeBinaryEarlyFermatRows

namespace OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 40000

private def rows0 : List (ℕ × Bool × ℕ) := [(20089, false, 5)]

private theorem rows0_checked : rows0.all earlyFermatRowCheck = true := by
  decide +kernel

private def rows1 : List (ℕ × Bool × ℕ) := [(20123, false, 7)]

private theorem rows1_checked : rows1.all earlyFermatRowCheck = true := by
  decide +kernel

private def rows2 : List (ℕ × Bool × ℕ) := [(20563, false, 73)]

private theorem rows2_checked : rows2.all earlyFermatRowCheck = true := by
  decide +kernel

private def rows3 : List (ℕ × Bool × ℕ) := [(20809, false, 5)]

private theorem rows3_checked : rows3.all earlyFermatRowCheck = true := by
  decide +kernel

private def rows4 : List (ℕ × Bool × ℕ) := [(21577, true, 433)]

private theorem rows4_checked : rows4.all earlyFermatRowCheck = true := by
  decide +kernel

private def rows5 : List (ℕ × Bool × ℕ) := [(21601, false, 67)]

private theorem rows5_checked : rows5.all earlyFermatRowCheck = true := by
  decide +kernel

private def rows6 : List (ℕ × Bool × ℕ) := [(21713, true, 97)]

private theorem rows6_checked : rows6.all earlyFermatRowCheck = true := by
  decide +kernel

private def rows7 : List (ℕ × Bool × ℕ) := [(21817, true, 1297)]

private theorem rows7_checked : rows7.all earlyFermatRowCheck = true := by
  decide +kernel

private theorem rowsThrough1_checked :
    (rows0 ++ rows1).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rows0) (right := rows1)
    rows0_checked rows1_checked

private theorem rowsThrough2_checked :
    (rows0 ++ rows1 ++ rows2).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rows0 ++ rows1) (right := rows2)
    rowsThrough1_checked rows2_checked

private theorem rowsThrough3_checked :
    (rows0 ++ rows1 ++ rows2 ++ rows3).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rows0 ++ rows1 ++ rows2) (right := rows3)
    rowsThrough2_checked rows3_checked

private theorem rowsThrough4_checked :
    (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rows0 ++ rows1 ++ rows2 ++ rows3) (right := rows4)
    rowsThrough3_checked rows4_checked

private theorem rowsThrough5_checked :
    (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4) (right := rows5)
    rowsThrough4_checked rows5_checked

private theorem rowsThrough6_checked :
    (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5) (right := rows6)
    rowsThrough5_checked rows6_checked

private theorem rowsThrough7_checked :
    (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7).all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6) (right := rows7)
    rowsThrough6_checked rows7_checked

def earlyFermatRowsPart05 : List (ℕ × Bool × ℕ) :=
  rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7

theorem earlyFermatRowsPart05_checked : earlyFermatRowsPart05.all earlyFermatRowCheck = true :=
  rowsThrough7_checked

#print axioms earlyFermatRowsPart05_checked

end OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows
