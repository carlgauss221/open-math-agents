import Erdos1052Z11NineThreeBinaryEarlyFermatRows

namespace OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 40000

private def rows0 : List (ℕ × Bool × ℕ) :=
  [(2657, true, 193), (3323, false, 7), (3433, true, 433), (4339, false, 262657)]

private theorem rows0_checked : rows0.all earlyFermatRowCheck = true := by
  decide +kernel

private def rows1 : List (ℕ × Bool × ℕ) :=
  [(5393, true, 97), (5689, false, 5), (5939, false, 7), (6163, false, 73)]

private theorem rows1_checked : rows1.all earlyFermatRowCheck = true := by
  decide +kernel

def earlyFermatRowsPart00 : List (ℕ × Bool × ℕ) :=
  rows0 ++ rows1

theorem earlyFermatRowsPart00_checked : earlyFermatRowsPart00.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rows0) (right := rows1) rows0_checked rows1_checked

#print axioms earlyFermatRowsPart00_checked

end OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows
