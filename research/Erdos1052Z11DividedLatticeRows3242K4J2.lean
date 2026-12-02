import Erdos1052Z11DividedLatticeRows3242K4J2P01
import Erdos1052Z11DividedLatticeRows3242K4J2P02
import Erdos1052Z11DividedLatticeRows3242K4J2P03

namespace OMA.Erdos1052Z11DividedLatticeRows3242

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k4_j2_covered3242 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 4 2 row = true := by
  by_cases hBefore4513 : w < 4513
  · exact divided_rows_k4_j2_p01_covered3242 hwLo hBefore4513
  by_cases hBefore4576 : w < 4576
  · exact divided_rows_k4_j2_p02_covered3242 (Nat.le_of_not_gt hBefore4513) hBefore4576
  exact divided_rows_k4_j2_p03_covered3242 (Nat.le_of_not_gt hBefore4576) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3242
