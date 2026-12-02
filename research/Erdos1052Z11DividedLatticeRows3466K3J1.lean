import Erdos1052Z11DividedLatticeRows3466K3J1P01
import Erdos1052Z11DividedLatticeRows3466K3J1P02
import Erdos1052Z11DividedLatticeRows3466K3J1P03

namespace OMA.Erdos1052Z11DividedLatticeRows3466

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k3_j1_covered3466 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 3 1 row = true := by
  by_cases hBefore4364 : w < 4364
  · exact divided_rows_k3_j1_p01_covered3466 hwLo hBefore4364
  by_cases hBefore4408 : w < 4408
  · exact divided_rows_k3_j1_p02_covered3466 (Nat.le_of_not_gt hBefore4364) hBefore4408
  exact divided_rows_k3_j1_p03_covered3466 (Nat.le_of_not_gt hBefore4408) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3466
