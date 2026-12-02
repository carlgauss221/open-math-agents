import Erdos1052Z11NineThreeBinaryEarlyFermatRows

namespace OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 40000

private def rows0 : List (ℕ × Bool × ℕ) :=
  [(9257, true, 241), (9473, false, 23), (10729, false, 5), (11617, true, 1153)]

private theorem rows0_checked : rows0.all earlyFermatRowCheck = true := by
  decide +kernel

private def rows1 : List (ℕ × Bool × ℕ) :=
  [(12611, false, 7), (12763, false, 262657), (13033, true, 33975937), (13331, false, 7)]

private theorem rows1_checked : rows1.all earlyFermatRowCheck = true := by
  decide +kernel

def earlyFermatRowsPart02 : List (ℕ × Bool × ℕ) :=
  rows0 ++ rows1

theorem earlyFermatRowsPart02_checked : earlyFermatRowsPart02.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rows0) (right := rows1) rows0_checked rows1_checked

#print axioms earlyFermatRowsPart02_checked

end OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows
