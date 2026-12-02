import Erdos1052Z11DividedLatticeRows3466K3J2P01
import Erdos1052Z11DividedLatticeRows3466K3J2P02
import Erdos1052Z11DividedLatticeRows3466K3J2P03

namespace OMA.Erdos1052Z11DividedLatticeRows3466

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k3_j2_covered3466 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3466 3 2 row = true := by
  by_cases hBefore4365 : w < 4365
  · exact divided_rows_k3_j2_p01_covered3466 hwLo hBefore4365
  by_cases hBefore4409 : w < 4409
  · exact divided_rows_k3_j2_p02_covered3466 (Nat.le_of_not_gt hBefore4365) hBefore4409
  exact divided_rows_k3_j2_p03_covered3466 (Nat.le_of_not_gt hBefore4409) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3466
