import Erdos1052Z11DividedLatticeRows3022K4J2P01
import Erdos1052Z11DividedLatticeRows3022K4J2P02

namespace OMA.Erdos1052Z11DividedLatticeRows3022

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeDataEarly (earlyTerminalOddPartCap)
open OMA.Erdos1052Z11DividedLatticeChecksEarly (checkEarlyDividedTerminalRow)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k4_j2_covered3022 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkEarlyDividedTerminalRow 3022 4 2 row = true := by
  by_cases hBefore4531 : w < 4531
  · exact divided_rows_k4_j2_p01_covered3022 hwLo hBefore4531
  exact divided_rows_k4_j2_p02_covered3022 (Nat.le_of_not_gt hBefore4531) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3022
