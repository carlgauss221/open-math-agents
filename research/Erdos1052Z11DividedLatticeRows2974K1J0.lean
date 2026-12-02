import Erdos1052Z11DividedLatticeRows2974K1J0P01
import Erdos1052Z11DividedLatticeRows2974K1J0P02
import Erdos1052Z11DividedLatticeRows2974K1J0P03
import Erdos1052Z11DividedLatticeRows2974K1J0P04
import Erdos1052Z11DividedLatticeRows2974K1J0P05Limit

namespace OMA.Erdos1052Z11DividedLatticeRows2974

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeChecks2974

theorem divided_rows_k1_j0_covered2974 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4196) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkDividedTerminalRow2974 1 0 row = true := by
  by_cases hBefore4082 : w < 4082
  · exact divided_rows_k1_j0_p01_covered2974 hwLo hBefore4082
  by_cases hBefore4097 : w < 4097
  · exact divided_rows_k1_j0_p02_covered2974 (Nat.le_of_not_gt hBefore4082) hBefore4097
  by_cases hBefore4112 : w < 4112
  · exact divided_rows_k1_j0_p03_covered2974 (Nat.le_of_not_gt hBefore4097) hBefore4112
  by_cases hBefore4154 : w < 4154
  · exact divided_rows_k1_j0_p04_covered2974 (Nat.le_of_not_gt hBefore4112) hBefore4154
  exact divided_rows_k1_j0_p05Limit_covered2974 (Nat.le_of_not_gt hBefore4154) hwHi

end OMA.Erdos1052Z11DividedLatticeRows2974
