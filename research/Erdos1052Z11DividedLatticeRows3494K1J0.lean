import Erdos1052Z11DividedLatticeRows3494K1J0P01

namespace OMA.Erdos1052Z11DividedLatticeRows3494

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k1_j0_covered3494 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4196) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3494 1 0 row = true := by
  exact divided_rows_k1_j0_p01_covered3494 hwLo hwHi

end OMA.Erdos1052Z11DividedLatticeRows3494
