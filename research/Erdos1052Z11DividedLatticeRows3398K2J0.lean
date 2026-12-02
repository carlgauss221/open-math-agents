import Erdos1052Z11DividedLatticeRows3398K2J0P01
import Erdos1052Z11DividedLatticeRows3398K2J0P02
import Erdos1052Z11DividedLatticeRows3398K2J0P03

namespace OMA.Erdos1052Z11DividedLatticeRows3398

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k2_j0_covered3398 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 2 0 row = true := by
  by_cases hBefore4239 : w < 4239
  · exact divided_rows_k2_j0_p01_covered3398 hwLo hBefore4239
  by_cases hBefore4283 : w < 4283
  · exact divided_rows_k2_j0_p02_covered3398 (Nat.le_of_not_gt hBefore4239) hBefore4283
  exact divided_rows_k2_j0_p03_covered3398 (Nat.le_of_not_gt hBefore4283) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3398
