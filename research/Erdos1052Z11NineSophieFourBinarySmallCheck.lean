import Erdos1052Z11NineSophieExtendedResiduesForThreeChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieFourBinaryResidues

open private scanWindow row_of_scan_window from Erdos1052Z11NineSophieLowElevenResidueScan
open private lower_raw_avoids from Erdos1052Z11NineSophieExtendedResiduesForThreeChecks

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem lower_checked : scanWindow 1329 750 = true := by decide +kernel

theorem sophie_four_lower_avoids_raw_residue {a : ℕ} (hLo : 1329 ≤ a) (hHi : a ≤ 2078)
    (sign : Bool) :
    (((2 : ℕ) ^ a % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641 ∉
      ([2, 10, 14639, 14631] : List ℕ) := by
  have hOffset : a - 1329 < 750 := by omega
  have hRow := row_of_scan_window lower_checked hOffset
  rw [Nat.add_sub_of_le hLo] at hRow
  exact lower_raw_avoids (hHi.trans (by decide)) hRow sign

#print axioms sophie_four_lower_avoids_raw_residue

end OMA.Erdos1052Z11NineSophieFourBinaryResidues
