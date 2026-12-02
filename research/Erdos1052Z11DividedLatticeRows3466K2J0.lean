import Erdos1052Z11DividedLatticeRows3466K2J0P01
import Erdos1052Z11DividedLatticeRows3466K2J0P02
import Erdos1052Z11DividedLatticeRows3466K2J0P03
import Erdos1052Z11DividedLatticeRows3466K2J0P04

namespace OMA.Erdos1052Z11DividedLatticeRows3466

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k2_j0_covered3466 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 2 0 row = true := by
  by_cases hBefore4236 : w < 4236
  · exact divided_rows_k2_j0_p01_covered3466 hwLo hBefore4236
  by_cases hBefore4276 : w < 4276
  · exact divided_rows_k2_j0_p02_covered3466 (Nat.le_of_not_gt hBefore4236) hBefore4276
  by_cases hBefore4316 : w < 4316
  · exact divided_rows_k2_j0_p03_covered3466 (Nat.le_of_not_gt hBefore4276) hBefore4316
  exact divided_rows_k2_j0_p04_covered3466 (Nat.le_of_not_gt hBefore4316) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3466
