import Erdos1052Z11DividedLatticeRows3022K5J2P01
import Erdos1052Z11DividedLatticeRows3022K5J2P02
import Erdos1052Z11DividedLatticeRows3022K5J2P03

namespace OMA.Erdos1052Z11DividedLatticeRows3022

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeDataEarly (earlyTerminalOddPartCap)
open OMA.Erdos1052Z11DividedLatticeChecksEarly (checkEarlyDividedTerminalRow)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k5_j2_covered3022 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkEarlyDividedTerminalRow 3022 5 2 row = true := by
  by_cases hBefore4699 : w < 4699
  · exact divided_rows_k5_j2_p01_covered3022 hwLo hBefore4699
  by_cases hBefore4819 : w < 4819
  · exact divided_rows_k5_j2_p02_covered3022 (Nat.le_of_not_gt hBefore4699) hBefore4819
  exact divided_rows_k5_j2_p03_covered3022 (Nat.le_of_not_gt hBefore4819) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3022
