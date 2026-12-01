import Mathlib.Tactic.IntervalCases
import Erdos1052Z11FiveLargeElevenResidueWindows00To00
import Erdos1052Z11FiveLargeElevenResidueWindows01To04
import Erdos1052Z11FiveLargeElevenResidueWindows05To08
import Erdos1052Z11FiveLargeElevenResidueWindows09To12
import Erdos1052Z11FiveLargeElevenResidueWindows13To16
import Erdos1052Z11FiveLargeElevenResidueWindows17To20
import Erdos1052Z11FiveLargeElevenResidueWindows21To22
import Erdos1052Z11SixLargeOneNonseedResidueWindows23To26
import Erdos1052Z11SixLargeOneNonseedResidueWindows27To30
import Erdos1052Z11SixLargeOneNonseedResidueWindows31To34
import Erdos1052Z11SixLargeOneNonseedResidueWindows35To38
import Erdos1052Z11SixLargeOneNonseedResidueWindows39To42

namespace OMA.Erdos1052Z11SixLargeOneNonseedResidues

open OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues

set_option maxRecDepth 22000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 100000

private theorem full_windows_checked {i : ℕ} (hi : i < 42) :
    checkElevenResidueWindow (1024 * i) 1024 = true := by
  interval_cases i
  · exact residue_window_checked_00
  · exact residue_window_checked_01
  · exact residue_window_checked_02
  · exact residue_window_checked_03
  · exact residue_window_checked_04
  · exact residue_window_checked_05
  · exact residue_window_checked_06
  · exact residue_window_checked_07
  · exact residue_window_checked_08
  · exact residue_window_checked_09
  · exact residue_window_checked_10
  · exact residue_window_checked_11
  · exact residue_window_checked_12
  · exact residue_window_checked_13
  · exact residue_window_checked_14
  · exact residue_window_checked_15
  · exact residue_window_checked_16
  · exact residue_window_checked_17
  · exact residue_window_checked_18
  · exact residue_window_checked_19
  · exact residue_window_checked_20
  · exact residue_window_checked_21
  · exact residue_window_checked_22
  · exact six_large_eleven_window_checked_23
  · exact six_large_eleven_window_checked_24
  · exact six_large_eleven_window_checked_25
  · exact six_large_eleven_window_checked_26
  · exact six_large_eleven_window_checked_27
  · exact six_large_eleven_window_checked_28
  · exact six_large_eleven_window_checked_29
  · exact six_large_eleven_window_checked_30
  · exact six_large_eleven_window_checked_31
  · exact six_large_eleven_window_checked_32
  · exact six_large_eleven_window_checked_33
  · exact six_large_eleven_window_checked_34
  · exact six_large_eleven_window_checked_35
  · exact six_large_eleven_window_checked_36
  · exact six_large_eleven_window_checked_37
  · exact six_large_eleven_window_checked_38
  · exact six_large_eleven_window_checked_39
  · exact six_large_eleven_window_checked_40
  · exact six_large_eleven_window_checked_41

private theorem single_nonseed_row_mem {k : ℕ} (hk : k ≤ 15) :
    (2 ^ (2681 + 149*k), 10 ^ (747 + 45*k)) ∈ elevenResidueBounds := by
  rw [elevenResidueBounds]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), List.mem_cons_self⟩))

/-- The binary residue accommodates the eleven correction throughout the
six-large-prime exponent interval. -/
theorem six_large_single_nonseed_eleven_residue_of_le {t k : ℕ}
    (ht : t ≤ 43019) (hk : k ≤ 15) :
    (11 : ℕ) ^ (2*t) % 2 ^ (2681 + 149*k) + 10 ^ (747 + 45*k) <
      2 ^ (2681 + 149*k) := by
  have hRow := single_nonseed_row_mem hk
  have hMod : (2 : ℕ) ^ (2681 + 149*k) ∣ 2 ^ 4916 := pow_dvd_pow 2 (by omega)
  by_cases htFull : t < 43008
  · have hBlock : t / 1024 < 42 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < (1024 : ℕ))).mpr htFull
    have hBound := eleven_residue_of_checked_window (full_windows_checked hBlock)
      (Nat.mod_lt t (by decide : 0 < (1024 : ℕ))) hRow hMod
    rw [Nat.div_add_mod t 1024] at hBound
    exact hBound
  · have hOffset : t - 43008 < 12 := by omega
    have hBound := eleven_residue_of_checked_window six_large_eleven_window_checked_42 hOffset hRow hMod
    have hIndex : 43008 + (t - 43008) = t := by omega
    rw [hIndex] at hBound
    exact hBound

#print axioms six_large_single_nonseed_eleven_residue_of_le

end OMA.Erdos1052Z11SixLargeOneNonseedResidues
