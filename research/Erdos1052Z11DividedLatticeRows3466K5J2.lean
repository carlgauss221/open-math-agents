import Erdos1052Z11DividedLatticeRows3466K5J2P01
import Erdos1052Z11DividedLatticeRows3466K5J2P02
import Erdos1052Z11DividedLatticeRows3466K5J2P03
import Erdos1052Z11DividedLatticeRows3466K5J2P04
import Erdos1052Z11DividedLatticeRows3466K5J2P05
import Erdos1052Z11DividedLatticeRows3466K5J2P06
import Erdos1052Z11DividedLatticeRows3466K5J2P07

namespace OMA.Erdos1052Z11DividedLatticeRows3466

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k5_j2_covered3466 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 5 2 row = true := by
  by_cases hBefore4647 : w < 4647
  · exact divided_rows_k5_j2_p01_covered3466 hwLo hBefore4647
  by_cases hBefore4699 : w < 4699
  · exact divided_rows_k5_j2_p02_covered3466 (Nat.le_of_not_gt hBefore4647) hBefore4699
  by_cases hBefore4754 : w < 4754
  · exact divided_rows_k5_j2_p03_covered3466 (Nat.le_of_not_gt hBefore4699) hBefore4754
  by_cases hBefore4809 : w < 4809
  · exact divided_rows_k5_j2_p04_covered3466 (Nat.le_of_not_gt hBefore4754) hBefore4809
  by_cases hBefore4869 : w < 4869
  · exact divided_rows_k5_j2_p05_covered3466 (Nat.le_of_not_gt hBefore4809) hBefore4869
  by_cases hBefore4932 : w < 4932
  · exact divided_rows_k5_j2_p06_covered3466 (Nat.le_of_not_gt hBefore4869) hBefore4932
  exact divided_rows_k5_j2_p07_covered3466 (Nat.le_of_not_gt hBefore4932) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3466
