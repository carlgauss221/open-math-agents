import Erdos1052Z11DividedLatticeRows3214K5J4P01
import Erdos1052Z11DividedLatticeRows3214K5J4P02
import Erdos1052Z11DividedLatticeRows3214K5J4P03
import Erdos1052Z11DividedLatticeRows3214K5J4P04

namespace OMA.Erdos1052Z11DividedLatticeRows3214

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k5_j4_covered3214 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3214 5 4 row = true := by
  by_cases hBefore4672 : w < 4672
  · exact divided_rows_k5_j4_p01_covered3214 hwLo hBefore4672
  by_cases hBefore4749 : w < 4749
  · exact divided_rows_k5_j4_p02_covered3214 (Nat.le_of_not_gt hBefore4672) hBefore4749
  by_cases hBefore4838 : w < 4838
  · exact divided_rows_k5_j4_p03_covered3214 (Nat.le_of_not_gt hBefore4749) hBefore4838
  exact divided_rows_k5_j4_p04_covered3214 (Nat.le_of_not_gt hBefore4838) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3214
