import Erdos1052Z11DividedLatticeRows3494K5J1P01
import Erdos1052Z11DividedLatticeRows3494K5J1P02
import Erdos1052Z11DividedLatticeRows3494K5J1P03
import Erdos1052Z11DividedLatticeRows3494K5J1P04
import Erdos1052Z11DividedLatticeRows3494K5J1P05
import Erdos1052Z11DividedLatticeRows3494K5J1P06
import Erdos1052Z11DividedLatticeRows3494K5J1P07

namespace OMA.Erdos1052Z11DividedLatticeRows3494

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k5_j1_covered3494 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3494 5 1 row = true := by
  by_cases hBefore4647 : w < 4647
  · exact divided_rows_k5_j1_p01_covered3494 hwLo hBefore4647
  by_cases hBefore4696 : w < 4696
  · exact divided_rows_k5_j1_p02_covered3494 (Nat.le_of_not_gt hBefore4647) hBefore4696
  by_cases hBefore4749 : w < 4749
  · exact divided_rows_k5_j1_p03_covered3494 (Nat.le_of_not_gt hBefore4696) hBefore4749
  by_cases hBefore4804 : w < 4804
  · exact divided_rows_k5_j1_p04_covered3494 (Nat.le_of_not_gt hBefore4749) hBefore4804
  by_cases hBefore4859 : w < 4859
  · exact divided_rows_k5_j1_p05_covered3494 (Nat.le_of_not_gt hBefore4804) hBefore4859
  by_cases hBefore4919 : w < 4919
  · exact divided_rows_k5_j1_p06_covered3494 (Nat.le_of_not_gt hBefore4859) hBefore4919
  exact divided_rows_k5_j1_p07_covered3494 (Nat.le_of_not_gt hBefore4919) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3494
