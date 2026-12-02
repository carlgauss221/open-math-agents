import Erdos1052Z11DividedLatticeRows3242K5J2P01
import Erdos1052Z11DividedLatticeRows3242K5J2P02
import Erdos1052Z11DividedLatticeRows3242K5J2P03
import Erdos1052Z11DividedLatticeRows3242K5J2P04
import Erdos1052Z11DividedLatticeRows3242K5J2P05

namespace OMA.Erdos1052Z11DividedLatticeRows3242

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k5_j2_covered3242 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 5 2 row = true := by
  by_cases hBefore4670 : w < 4670
  · exact divided_rows_k5_j2_p01_covered3242 hwLo hBefore4670
  by_cases hBefore4744 : w < 4744
  · exact divided_rows_k5_j2_p02_covered3242 (Nat.le_of_not_gt hBefore4670) hBefore4744
  by_cases hBefore4826 : w < 4826
  · exact divided_rows_k5_j2_p03_covered3242 (Nat.le_of_not_gt hBefore4744) hBefore4826
  by_cases hBefore4915 : w < 4915
  · exact divided_rows_k5_j2_p04_covered3242 (Nat.le_of_not_gt hBefore4826) hBefore4915
  exact divided_rows_k5_j2_p05_covered3242 (Nat.le_of_not_gt hBefore4915) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3242
