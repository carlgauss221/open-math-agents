import Erdos1052Z11DividedLatticeRows3242K3J2P01
import Erdos1052Z11DividedLatticeRows3242K3J2P02
import Erdos1052Z11DividedLatticeRows3242K3J2P03

namespace OMA.Erdos1052Z11DividedLatticeRows3242

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k3_j2_covered3242 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3242 3 2 row = true := by
  by_cases hBefore4376 : w < 4376
  · exact divided_rows_k3_j2_p01_covered3242 hwLo hBefore4376
  by_cases hBefore4432 : w < 4432
  · exact divided_rows_k3_j2_p02_covered3242 (Nat.le_of_not_gt hBefore4376) hBefore4432
  exact divided_rows_k3_j2_p03_covered3242 (Nat.le_of_not_gt hBefore4432) hwHi

end OMA.Erdos1052Z11DividedLatticeRows3242
