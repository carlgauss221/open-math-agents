import Erdos1052Z11DividedLatticeRows3338K1J0P01

namespace OMA.Erdos1052Z11DividedLatticeRows3338

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
  (checkRefinedCofactorLatticeRow refinedIntervalCap)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

theorem divided_rows_k1_j0_covered3338 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4196) :
    ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkRefinedCofactorLatticeRow 3338 1 0 row = true := by
  exact divided_rows_k1_j0_p01_covered3338 hwLo hwHi

end OMA.Erdos1052Z11DividedLatticeRows3338
