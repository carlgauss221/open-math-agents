import Erdos1052Z11DividedLatticeRows3022K2J0P01
import Erdos1052Z11DividedLatticeRows3022K2J0P02
import Erdos1052Z11DividedLatticeRows3022K2J0P03

namespace OMA.Erdos1052Z11DividedLatticeRows3022

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeDataEarly (earlyTerminalOddPartCap)
open OMA.Erdos1052Z11DividedLatticeChecksEarly (checkEarlyDividedTerminalRow)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k2_j0_covered3022 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkEarlyDividedTerminalRow 3022 2 0 row = true := by
  by_cases hBefore4213 : w < 4213
  · exact divided_rows_k2_j0_p01_covered3022 hwLo hBefore4213
  by_cases hBefore4277 : w < 4277
  · exact divided_rows_k2_j0_p02_covered3022 (Nat.le_of_not_gt hBefore4213) hBefore4277
  exact divided_rows_k2_j0_p03_covered3022 (Nat.le_of_not_gt hBefore4277) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3022
