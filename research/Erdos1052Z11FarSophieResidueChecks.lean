import Erdos1052Z11FarSophieResidueChecks1
import Erdos1052Z11FarSophieResidueChecks2
import Erdos1052Z11FarSophieResidueChecks3
import Erdos1052Z11FarSophieResidueChecks4
import Erdos1052Z11FarSophieResidueChecks5
import Erdos1052Z11FarSophieResidueChecks6
import Erdos1052Z11FarSophieResidueChecks7
import Mathlib.Tactic.IntervalCases
import Batteries.Tactic.Init

namespace OMA.Erdos1052Z11FarSophieResidueWindow

private theorem far_sophie_checked_chunk {k : ℕ} (hk : k < 49) :
    farSophieResidueWindowCheck (2503 + 1024 * k) (min 512 (24803 - 512 * k)) = true := by
  interval_cases k
  exacts [
    far_sophie_window_checked_00, far_sophie_window_checked_01, far_sophie_window_checked_02,
    far_sophie_window_checked_03, far_sophie_window_checked_04, far_sophie_window_checked_05,
    far_sophie_window_checked_06, far_sophie_window_checked_07, far_sophie_window_checked_08,
    far_sophie_window_checked_09, far_sophie_window_checked_10, far_sophie_window_checked_11,
    far_sophie_window_checked_12, far_sophie_window_checked_13, far_sophie_window_checked_14,
    far_sophie_window_checked_15, far_sophie_window_checked_16, far_sophie_window_checked_17,
    far_sophie_window_checked_18, far_sophie_window_checked_19, far_sophie_window_checked_20,
    far_sophie_window_checked_21, far_sophie_window_checked_22, far_sophie_window_checked_23,
    far_sophie_window_checked_24, far_sophie_window_checked_25, far_sophie_window_checked_26,
    far_sophie_window_checked_27, far_sophie_window_checked_28, far_sophie_window_checked_29,
    far_sophie_window_checked_30, far_sophie_window_checked_31, far_sophie_window_checked_32,
    far_sophie_window_checked_33, far_sophie_window_checked_34, far_sophie_window_checked_35,
    far_sophie_window_checked_36, far_sophie_window_checked_37, far_sophie_window_checked_38,
    far_sophie_window_checked_39, far_sophie_window_checked_40, far_sophie_window_checked_41,
    far_sophie_window_checked_42, far_sophie_window_checked_43, far_sophie_window_checked_44,
    far_sophie_window_checked_45, far_sophie_window_checked_46, far_sophie_window_checked_47,
    far_sophie_window_checked_48]

/-- Both Sophie factors have room for the positive correction throughout
the odd half-index window in the far seven-large profiles. -/
theorem far_sophie_residue_margins {s : ℕ} (hsOdd : Odd s) (hsLo : 2503 ≤ s)
    (hsHi : s < 52109) : FarSophieResidueMargins s := by
  let i := (s - 2503) / 2
  have hs1 := Nat.odd_iff.mp hsOdd
  have hsEq : 2503 + 2 * i = s := by dsimp only [i]; omega
  have hi : i < 24803 := by omega
  let k := i / 512
  let j := i % 512
  have hk : k < 49 := by dsimp only [k]; omega
  have hSplit : 512 * k + j = i := by dsimp only [k, j]; omega
  have hj : j < min 512 (24803 - 512 * k) := by
    have hj' : j < 512 := Nat.mod_lt _ (by decide)
    omega
  have hRow := far_sophie_residue_window_row (far_sophie_checked_chunk hk) hj
  rwa [show 2503 + 1024 * k + 2 * j = s by omega] at hRow

#print axioms far_sophie_residue_margins

end OMA.Erdos1052Z11FarSophieResidueWindow
