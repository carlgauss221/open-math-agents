import Erdos1052Z11DividedLatticeRows3466K4J1P01
import Erdos1052Z11DividedLatticeRows3466K4J1P02
import Erdos1052Z11DividedLatticeRows3466K4J1P03
import Erdos1052Z11DividedLatticeRows3466K4J1P04

namespace OMA.Erdos1052Z11DividedLatticeRows3466

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k4_j1_covered3466 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 4 1 row = true := by
  by_cases hBefore4494 : w < 4494
  · exact divided_rows_k4_j1_p01_covered3466 hwLo hBefore4494
  by_cases hBefore4542 : w < 4542
  · exact divided_rows_k4_j1_p02_covered3466 (Nat.le_of_not_gt hBefore4494) hBefore4542
  by_cases hBefore4591 : w < 4591
  · exact divided_rows_k4_j1_p03_covered3466 (Nat.le_of_not_gt hBefore4542) hBefore4591
  exact divided_rows_k4_j1_p04_covered3466 (Nat.le_of_not_gt hBefore4591) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3466
