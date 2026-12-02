import Erdos1052Z11DividedLatticeRows2974K3J0P01
import Erdos1052Z11DividedLatticeRows2974K3J0P02Limit

namespace OMA.Erdos1052Z11DividedLatticeRows2974

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeChecks2974

theorem divided_rows_k3_j0_covered2974 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkDividedTerminalRow2974 3 0 row = true := by
  by_cases hBefore4393 : w < 4393
  · exact divided_rows_k3_j0_p01_covered2974 hwLo hBefore4393
  exact divided_rows_k3_j0_p02Limit_covered2974 (Nat.le_of_not_gt hBefore4393) hwHi

end OMA.Erdos1052Z11DividedLatticeRows2974
