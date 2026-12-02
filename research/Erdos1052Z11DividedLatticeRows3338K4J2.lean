import Erdos1052Z11DividedLatticeRows3338K4J2P01
import Erdos1052Z11DividedLatticeRows3338K4J2P02
import Erdos1052Z11DividedLatticeRows3338K4J2P03

namespace OMA.Erdos1052Z11DividedLatticeRows3338

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k4_j2_covered3338 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 4 2 row = true := by
  by_cases hBefore4505 : w < 4505
  · exact divided_rows_k4_j2_p01_covered3338 hwLo hBefore4505
  by_cases hBefore4560 : w < 4560
  · exact divided_rows_k4_j2_p02_covered3338 (Nat.le_of_not_gt hBefore4505) hBefore4560
  exact divided_rows_k4_j2_p03_covered3338 (Nat.le_of_not_gt hBefore4560) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3338
