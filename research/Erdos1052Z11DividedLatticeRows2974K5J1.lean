import Erdos1052Z11DividedLatticeRows2974K5J1P01
import Erdos1052Z11DividedLatticeRows2974K5J1P02
import Erdos1052Z11DividedLatticeRows2974K5J1P03
import Erdos1052Z11DividedLatticeRows2974K5J1P04

namespace OMA.Erdos1052Z11DividedLatticeRows2974

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeChecks2974

theorem divided_rows_k5_j1_covered2974 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkDividedTerminalRow2974 5 1 row = true := by
  by_cases hBefore4698 : w < 4698
  · exact divided_rows_k5_j1_p01_covered2974 hwLo hBefore4698
  by_cases hBefore4798 : w < 4798
  · exact divided_rows_k5_j1_p02_covered2974 (Nat.le_of_not_gt hBefore4698) hBefore4798
  by_cases hBefore4898 : w < 4898
  · exact divided_rows_k5_j1_p03_covered2974 (Nat.le_of_not_gt hBefore4798) hBefore4898
  exact divided_rows_k5_j1_p04_covered2974 (Nat.le_of_not_gt hBefore4898) hwHi

end OMA.Erdos1052Z11DividedLatticeRows2974
