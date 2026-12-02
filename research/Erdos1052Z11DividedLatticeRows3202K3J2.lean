import Erdos1052Z11DividedLatticeRows3202K3J2P01
import Erdos1052Z11DividedLatticeRows3202K3J2P02
import Erdos1052Z11DividedLatticeRows3202K3J2P03

namespace OMA.Erdos1052Z11DividedLatticeRows3202

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k3_j2_covered3202 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3202 3 2 row = true := by
  by_cases hBefore4379 : w < 4379
  · exact divided_rows_k3_j2_p01_covered3202 hwLo hBefore4379
  by_cases hBefore4442 : w < 4442
  · exact divided_rows_k3_j2_p02_covered3202 (Nat.le_of_not_gt hBefore4379) hBefore4442
  exact divided_rows_k3_j2_p03_covered3202 (Nat.le_of_not_gt hBefore4442) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3202
