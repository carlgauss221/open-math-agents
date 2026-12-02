import Erdos1052Z11DividedLatticeRows3242K2J0P01
import Erdos1052Z11DividedLatticeRows3242K2J0P02
import Erdos1052Z11DividedLatticeRows3242K2J0P03

namespace OMA.Erdos1052Z11DividedLatticeRows3242

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k2_j0_covered3242 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 2 0 row = true := by
  by_cases hBefore4245 : w < 4245
  · exact divided_rows_k2_j0_p01_covered3242 hwLo hBefore4245
  by_cases hBefore4297 : w < 4297
  · exact divided_rows_k2_j0_p02_covered3242 (Nat.le_of_not_gt hBefore4245) hBefore4297
  exact divided_rows_k2_j0_p03_covered3242 (Nat.le_of_not_gt hBefore4297) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3242
