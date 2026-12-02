import Erdos1052Z11DividedLatticeRows3398K5J2P01
import Erdos1052Z11DividedLatticeRows3398K5J2P02
import Erdos1052Z11DividedLatticeRows3398K5J2P03
import Erdos1052Z11DividedLatticeRows3398K5J2P04
import Erdos1052Z11DividedLatticeRows3398K5J2P05
import Erdos1052Z11DividedLatticeRows3398K5J2P06

namespace OMA.Erdos1052Z11DividedLatticeRows3398

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k5_j2_covered3398 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3398 5 2 row = true := by
  by_cases hBefore4653 : w < 4653
  · exact divided_rows_k5_j2_p01_covered3398 hwLo hBefore4653
  by_cases hBefore4708 : w < 4708
  · exact divided_rows_k5_j2_p02_covered3398 (Nat.le_of_not_gt hBefore4653) hBefore4708
  by_cases hBefore4770 : w < 4770
  · exact divided_rows_k5_j2_p03_covered3398 (Nat.le_of_not_gt hBefore4708) hBefore4770
  by_cases hBefore4833 : w < 4833
  · exact divided_rows_k5_j2_p04_covered3398 (Nat.le_of_not_gt hBefore4770) hBefore4833
  by_cases hBefore4899 : w < 4899
  · exact divided_rows_k5_j2_p05_covered3398 (Nat.le_of_not_gt hBefore4833) hBefore4899
  exact divided_rows_k5_j2_p06_covered3398 (Nat.le_of_not_gt hBefore4899) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3398
