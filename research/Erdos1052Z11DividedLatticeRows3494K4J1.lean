import Erdos1052Z11DividedLatticeRows3494K4J1P01
import Erdos1052Z11DividedLatticeRows3494K4J1P02
import Erdos1052Z11DividedLatticeRows3494K4J1P03
import Erdos1052Z11DividedLatticeRows3494K4J1P04

namespace OMA.Erdos1052Z11DividedLatticeRows3494

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k4_j1_covered3494 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3494 4 1 row = true := by
  by_cases hBefore4494 : w < 4494
  · exact divided_rows_k4_j1_p01_covered3494 hwLo hBefore4494
  by_cases hBefore4538 : w < 4538
  · exact divided_rows_k4_j1_p02_covered3494 (Nat.le_of_not_gt hBefore4494) hBefore4538
  by_cases hBefore4586 : w < 4586
  · exact divided_rows_k4_j1_p03_covered3494 (Nat.le_of_not_gt hBefore4538) hBefore4586
  exact divided_rows_k4_j1_p04_covered3494 (Nat.le_of_not_gt hBefore4586) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3494
