import Erdos1052Z11DividedLatticeRows3338K5J1P01
import Erdos1052Z11DividedLatticeRows3338K5J1P02
import Erdos1052Z11DividedLatticeRows3338K5J1P03
import Erdos1052Z11DividedLatticeRows3338K5J1P04
import Erdos1052Z11DividedLatticeRows3338K5J1P05

namespace OMA.Erdos1052Z11DividedLatticeRows3338

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k5_j1_covered3338 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 5 1 row = true := by
  by_cases hBefore4659 : w < 4659
  · exact divided_rows_k5_j1_p01_covered3338 hwLo hBefore4659
  by_cases hBefore4722 : w < 4722
  · exact divided_rows_k5_j1_p02_covered3338 (Nat.le_of_not_gt hBefore4659) hBefore4722
  by_cases hBefore4787 : w < 4787
  · exact divided_rows_k5_j1_p03_covered3338 (Nat.le_of_not_gt hBefore4722) hBefore4787
  by_cases hBefore4861 : w < 4861
  · exact divided_rows_k5_j1_p04_covered3338 (Nat.le_of_not_gt hBefore4787) hBefore4861
  exact divided_rows_k5_j1_p05_covered3338 (Nat.le_of_not_gt hBefore4861) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3338
