import Erdos1052Z11DividedLatticeRows2974K2J0P01
import Erdos1052Z11DividedLatticeRows2974K2J0P02
import Erdos1052Z11DividedLatticeRows2974K2J0P03Limit

namespace OMA.Erdos1052Z11DividedLatticeRows2974

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeChecks2974

theorem divided_rows_k2_j0_covered2974 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkDividedTerminalRow2974 2 0 row = true := by
  by_cases hBefore4256 : w < 4256
  · exact divided_rows_k2_j0_p01_covered2974 hwLo hBefore4256
  by_cases hBefore4316 : w < 4316
  · exact divided_rows_k2_j0_p02_covered2974 (Nat.le_of_not_gt hBefore4256) hBefore4316
  exact divided_rows_k2_j0_p03Limit_covered2974 (Nat.le_of_not_gt hBefore4316) hwHi

end OMA.Erdos1052Z11DividedLatticeRows2974
