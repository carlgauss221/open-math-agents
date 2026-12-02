import Erdos1052Z11DividedLatticeRows3338K3J1P01
import Erdos1052Z11DividedLatticeRows3338K3J1P02
import Erdos1052Z11DividedLatticeRows3338K3J1P03

namespace OMA.Erdos1052Z11DividedLatticeRows3338

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k3_j1_covered3338 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 3 1 row = true := by
  by_cases hBefore4370 : w < 4370
  · exact divided_rows_k3_j1_p01_covered3338 hwLo hBefore4370
  by_cases hBefore4419 : w < 4419
  · exact divided_rows_k3_j1_p02_covered3338 (Nat.le_of_not_gt hBefore4370) hBefore4419
  exact divided_rows_k3_j1_p03_covered3338 (Nat.le_of_not_gt hBefore4419) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3338
