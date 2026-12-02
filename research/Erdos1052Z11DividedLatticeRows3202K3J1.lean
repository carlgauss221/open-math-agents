import Erdos1052Z11DividedLatticeRows3202K3J1P01
import Erdos1052Z11DividedLatticeRows3202K3J1P02
import Erdos1052Z11DividedLatticeRows3202K3J1P03

namespace OMA.Erdos1052Z11DividedLatticeRows3202

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k3_j1_covered3202 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3202 3 1 row = true := by
  by_cases hBefore4376 : w < 4376
  · exact divided_rows_k3_j1_p01_covered3202 hwLo hBefore4376
  by_cases hBefore4439 : w < 4439
  · exact divided_rows_k3_j1_p02_covered3202 (Nat.le_of_not_gt hBefore4376) hBefore4439
  exact divided_rows_k3_j1_p03_covered3202 (Nat.le_of_not_gt hBefore4439) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3202
