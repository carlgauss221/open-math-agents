import Erdos1052Z11DividedLatticeRows3338K2J0P01
import Erdos1052Z11DividedLatticeRows3338K2J0P02
import Erdos1052Z11DividedLatticeRows3338K2J0P03

namespace OMA.Erdos1052Z11DividedLatticeRows3338

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k2_j0_covered3338 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 2 0 row = true := by
  by_cases hBefore4240 : w < 4240
  · exact divided_rows_k2_j0_p01_covered3338 hwLo hBefore4240
  by_cases hBefore4286 : w < 4286
  · exact divided_rows_k2_j0_p02_covered3338 (Nat.le_of_not_gt hBefore4240) hBefore4286
  exact divided_rows_k2_j0_p03_covered3338 (Nat.le_of_not_gt hBefore4286) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3338
