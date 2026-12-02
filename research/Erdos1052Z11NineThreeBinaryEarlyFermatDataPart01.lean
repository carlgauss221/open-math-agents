import Erdos1052Z11NineThreeBinaryEarlyFermatRows

namespace OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 40000

private def rows0 : List (ℕ × Bool × ℕ) :=
  [(6211, false, 2593), (6353, true, 97), (7219, false, 262657), (7489, false, 5)]

private theorem rows0_checked : rows0.all earlyFermatRowCheck = true := by
  decide +kernel

private def rows1 : List (ℕ × Bool × ℕ) :=
  [(7499, false, 7), (8929, false, 5), (8971, false, 73), (9091, false, 271)]

private theorem rows1_checked : rows1.all earlyFermatRowCheck = true := by
  decide +kernel

def earlyFermatRowsPart01 : List (ℕ × Bool × ℕ) :=
  rows0 ++ rows1

theorem earlyFermatRowsPart01_checked : earlyFermatRowsPart01.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := rows0) (right := rows1) rows0_checked rows1_checked

#print axioms earlyFermatRowsPart01_checked

end OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows
