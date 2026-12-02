import Erdos1052Z11DividedLatticeRows3494K2J0P01
import Erdos1052Z11DividedLatticeRows3494K2J0P02
import Erdos1052Z11DividedLatticeRows3494K2J0P03
import Erdos1052Z11DividedLatticeRows3494K2J0P04

namespace OMA.Erdos1052Z11DividedLatticeRows3494

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k2_j0_covered3494 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3494 2 0 row = true := by
  by_cases hBefore4235 : w < 4235
  · exact divided_rows_k2_j0_p01_covered3494 hwLo hBefore4235
  by_cases hBefore4275 : w < 4275
  · exact divided_rows_k2_j0_p02_covered3494 (Nat.le_of_not_gt hBefore4235) hBefore4275
  by_cases hBefore4315 : w < 4315
  · exact divided_rows_k2_j0_p03_covered3494 (Nat.le_of_not_gt hBefore4275) hBefore4315
  exact divided_rows_k2_j0_p04_covered3494 (Nat.le_of_not_gt hBefore4315) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3494
