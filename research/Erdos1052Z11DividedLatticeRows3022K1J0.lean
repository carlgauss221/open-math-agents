import Erdos1052Z11DividedLatticeRows3022K1J0P01
import Erdos1052Z11DividedLatticeRows3022K1J0P02
import Erdos1052Z11DividedLatticeRows3022K1J0P03
import Erdos1052Z11DividedLatticeRows3022K1J0P04
import Erdos1052Z11DividedLatticeRows3022K1J0P05
import Erdos1052Z11DividedLatticeRows3022K1J0P06
import Erdos1052Z11DividedLatticeRows3022K1J0P07
import Erdos1052Z11DividedLatticeRows3022K1J0P08
import Erdos1052Z11DividedLatticeRows3022K1J0P09

namespace OMA.Erdos1052Z11DividedLatticeRows3022

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeDataEarly (earlyTerminalOddPartCap)
open OMA.Erdos1052Z11DividedLatticeChecksEarly (checkEarlyDividedTerminalRow)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k1_j0_covered3022 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4196) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkEarlyDividedTerminalRow 3022 1 0 row = true := by
  by_cases hBefore4076 : w < 4076
  · exact divided_rows_k1_j0_p01_covered3022 hwLo hBefore4076
  by_cases hBefore4085 : w < 4085
  · exact divided_rows_k1_j0_p02_covered3022 (Nat.le_of_not_gt hBefore4076) hBefore4085
  by_cases hBefore4101 : w < 4101
  · exact divided_rows_k1_j0_p03_covered3022 (Nat.le_of_not_gt hBefore4085) hBefore4101
  by_cases hBefore4117 : w < 4117
  · exact divided_rows_k1_j0_p04_covered3022 (Nat.le_of_not_gt hBefore4101) hBefore4117
  by_cases hBefore4133 : w < 4133
  · exact divided_rows_k1_j0_p05_covered3022 (Nat.le_of_not_gt hBefore4117) hBefore4133
  by_cases hBefore4149 : w < 4149
  · exact divided_rows_k1_j0_p06_covered3022 (Nat.le_of_not_gt hBefore4133) hBefore4149
  by_cases hBefore4165 : w < 4165
  · exact divided_rows_k1_j0_p07_covered3022 (Nat.le_of_not_gt hBefore4149) hBefore4165
  by_cases hBefore4184 : w < 4184
  · exact divided_rows_k1_j0_p08_covered3022 (Nat.le_of_not_gt hBefore4165) hBefore4184
  exact divided_rows_k1_j0_p09_covered3022 (Nat.le_of_not_gt hBefore4184) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3022
