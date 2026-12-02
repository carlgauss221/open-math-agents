import Erdos1052Z11DividedLatticeRows3214K4J3P01
import Erdos1052Z11DividedLatticeRows3214K4J3P02
import Erdos1052Z11DividedLatticeRows3214K4J3P03

namespace OMA.Erdos1052Z11DividedLatticeRows3214

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k4_j3_covered3214 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3214 4 3 row = true := by
  by_cases hBefore4513 : w < 4513
  · exact divided_rows_k4_j3_p01_covered3214 hwLo hBefore4513
  by_cases hBefore4579 : w < 4579
  · exact divided_rows_k4_j3_p02_covered3214 (Nat.le_of_not_gt hBefore4513) hBefore4579
  exact divided_rows_k4_j3_p03_covered3214 (Nat.le_of_not_gt hBefore4579) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3214
