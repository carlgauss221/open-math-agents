import Erdos1052Z11DividedLatticeRows3202K5J1P01
import Erdos1052Z11DividedLatticeRows3202K5J1P02
import Erdos1052Z11DividedLatticeRows3202K5J1P03
import Erdos1052Z11DividedLatticeRows3202K5J1P04

namespace OMA.Erdos1052Z11DividedLatticeRows3202

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k5_j1_covered3202 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3202 5 1 row = true := by
  by_cases hBefore4672 : w < 4672
  · exact divided_rows_k5_j1_p01_covered3202 hwLo hBefore4672
  by_cases hBefore4753 : w < 4753
  · exact divided_rows_k5_j1_p02_covered3202 (Nat.le_of_not_gt hBefore4672) hBefore4753
  by_cases hBefore4842 : w < 4842
  · exact divided_rows_k5_j1_p03_covered3202 (Nat.le_of_not_gt hBefore4753) hBefore4842
  exact divided_rows_k5_j1_p04_covered3202 (Nat.le_of_not_gt hBefore4842) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3202
