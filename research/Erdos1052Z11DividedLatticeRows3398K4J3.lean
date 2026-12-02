import Erdos1052Z11DividedLatticeRows3398K4J3P01
import Erdos1052Z11DividedLatticeRows3398K4J3P02
import Erdos1052Z11DividedLatticeRows3398K4J3P03

namespace OMA.Erdos1052Z11DividedLatticeRows3398

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k4_j3_covered3398 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 4 3 row = true := by
  by_cases hBefore4499 : w < 4499
  · exact divided_rows_k4_j3_p01_covered3398 hwLo hBefore4499
  by_cases hBefore4548 : w < 4548
  · exact divided_rows_k4_j3_p02_covered3398 (Nat.le_of_not_gt hBefore4499) hBefore4548
  exact divided_rows_k4_j3_p03_covered3398 (Nat.le_of_not_gt hBefore4548) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3398
