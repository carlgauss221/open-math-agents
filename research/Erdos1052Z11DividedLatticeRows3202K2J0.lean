import Erdos1052Z11DividedLatticeRows3202K2J0P01
import Erdos1052Z11DividedLatticeRows3202K2J0P02
import Erdos1052Z11DividedLatticeRows3202K2J0P03

namespace OMA.Erdos1052Z11DividedLatticeRows3202

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k2_j0_covered3202 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3202 2 0 row = true := by
  by_cases hBefore4251 : w < 4251
  · exact divided_rows_k2_j0_p01_covered3202 hwLo hBefore4251
  by_cases hBefore4306 : w < 4306
  · exact divided_rows_k2_j0_p02_covered3202 (Nat.le_of_not_gt hBefore4251) hBefore4306
  exact divided_rows_k2_j0_p03_covered3202 (Nat.le_of_not_gt hBefore4306) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3202
