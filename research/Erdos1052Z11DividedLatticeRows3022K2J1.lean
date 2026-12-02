import Erdos1052Z11DividedLatticeRows3022K2J1P01
import Erdos1052Z11DividedLatticeRows3022K2J1P02

namespace OMA.Erdos1052Z11DividedLatticeRows3022

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeDataEarly (earlyTerminalOddPartCap)
open OMA.Erdos1052Z11DividedLatticeChecksEarly (checkEarlyDividedTerminalRow)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k2_j1_covered3022 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkEarlyDividedTerminalRow 3022 2 1 row = true := by
  by_cases hBefore4260 : w < 4260
  · exact divided_rows_k2_j1_p01_covered3022 hwLo hBefore4260
  exact divided_rows_k2_j1_p02_covered3022 (Nat.le_of_not_gt hBefore4260) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3022
