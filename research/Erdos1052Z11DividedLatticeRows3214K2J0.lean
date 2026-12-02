import Erdos1052Z11DividedLatticeRows3214K2J0P01
import Erdos1052Z11DividedLatticeRows3214K2J0P02
import Erdos1052Z11DividedLatticeRows3214K2J0P03

namespace OMA.Erdos1052Z11DividedLatticeRows3214

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k2_j0_covered3214 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3214 2 0 row = true := by
  by_cases hBefore4248 : w < 4248
  · exact divided_rows_k2_j0_p01_covered3214 hwLo hBefore4248
  by_cases hBefore4303 : w < 4303
  · exact divided_rows_k2_j0_p02_covered3214 (Nat.le_of_not_gt hBefore4248) hBefore4303
  exact divided_rows_k2_j0_p03_covered3214 (Nat.le_of_not_gt hBefore4303) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3214
