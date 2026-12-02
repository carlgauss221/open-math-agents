import Erdos1052Z11DividedLatticeRows3398K3J0P01
import Erdos1052Z11DividedLatticeRows3398K3J0P02
import Erdos1052Z11DividedLatticeRows3398K3J0P03

namespace OMA.Erdos1052Z11DividedLatticeRows3398

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k3_j0_covered3398 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 3 0 row = true := by
  by_cases hBefore4365 : w < 4365
  · exact divided_rows_k3_j0_p01_covered3398 hwLo hBefore4365
  by_cases hBefore4412 : w < 4412
  · exact divided_rows_k3_j0_p02_covered3398 (Nat.le_of_not_gt hBefore4365) hBefore4412
  exact divided_rows_k3_j0_p03_covered3398 (Nat.le_of_not_gt hBefore4412) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3398
