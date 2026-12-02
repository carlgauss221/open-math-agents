import Erdos1052Z11DividedLatticeRows3494K3J2P01
import Erdos1052Z11DividedLatticeRows3494K3J2P02
import Erdos1052Z11DividedLatticeRows3494K3J2P03
import Erdos1052Z11DividedLatticeRows3494K3J2P04

namespace OMA.Erdos1052Z11DividedLatticeRows3494

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k3_j2_covered3494 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3494 3 2 row = true := by
  by_cases hBefore4361 : w < 4361
  · exact divided_rows_k3_j2_p01_covered3494 hwLo hBefore4361
  by_cases hBefore4405 : w < 4405
  · exact divided_rows_k3_j2_p02_covered3494 (Nat.le_of_not_gt hBefore4361) hBefore4405
  by_cases hBefore4449 : w < 4449
  · exact divided_rows_k3_j2_p03_covered3494 (Nat.le_of_not_gt hBefore4405) hBefore4449
  exact divided_rows_k3_j2_p04_covered3494 (Nat.le_of_not_gt hBefore4449) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3494
