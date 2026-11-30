import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear1
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear2
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear3
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear4
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear5
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear6
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear7
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear8
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear9
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear10
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear11
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear12
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear13
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear14
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear15
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear16
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear17
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear18
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear19
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear20
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear21
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear22
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear23
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstNear24
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstFarther1
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstFarther2
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstFarther3
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstFarther4
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstFarther5
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstFarther6
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstFarther7
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstFarther8
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstFarther9
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstFarther10
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstFarther11
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstFarther12
import Erdos1052Z11NearExactTenSeventhWindowChecksFirstFarther13
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondNear1
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondNear2
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondNear3
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondNear4
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondNear5
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondNear6
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondNear7
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondNear8
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondNear9
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondNear10
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondNear11
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondNear12
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondNear13
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondNear14
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondFarther1
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondFarther2
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondFarther3
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondFarther4
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondFarther5
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondFarther6
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondFarther7
import Erdos1052Z11NearExactTenSeventhWindowChecksSecondFarther8

namespace OMA.Erdos1052Z11NearExactTenSeventhWindowChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeventhThresholds
  (SeventhCutoffRow SeventhExceptionBlock exceptionBlocks exceptionPrefixes)
open OMA.Erdos1052Z11NearExactTenSeventhWindowExclusion (seventhWindowEmpty)

set_option maxRecDepth 36000
set_option maxHeartbeats 0

private theorem first_near_blocks_checked (i : ℕ)
    (hi : i < (exceptionBlocks 57541523965341613 25364273089539473407).length) :
    seventhBlockWindowCheck 57541523965341613 25364273089539473407 (exceptionBlocks 57541523965341613 25364273089539473407)[i] = true := by
  have hBound : i < 60 := hi
  have hCases : (i < 2) ∨
      (2 ≤ i ∧ i < 8) ∨
      (8 ≤ i ∧ i < 10) ∨
      (10 ≤ i ∧ i < 12) ∨
      (12 ≤ i ∧ i < 16) ∨
      (16 ≤ i ∧ i < 18) ∨
      (18 ≤ i ∧ i < 19) ∨
      (19 ≤ i ∧ i < 20) ∨
      (20 ≤ i ∧ i < 21) ∨
      (21 ≤ i ∧ i < 22) ∨
      (22 ≤ i ∧ i < 23) ∨
      (23 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 27) ∨
      (27 ≤ i ∧ i < 30) ∨
      (30 ≤ i ∧ i < 31) ∨
      (31 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 33) ∨
      (33 ≤ i ∧ i < 35) ∨
      (35 ≤ i ∧ i < 39) ∨
      (39 ≤ i ∧ i < 40) ∨
      (40 ≤ i ∧ i < 41) ∨
      (41 ≤ i ∧ i < 46) ∨
      (46 ≤ i ∧ i < 51) ∨
      (51 ≤ i ∧ i < 60) := by omega
  rcases hCases with h0  | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩
  · exact block_checked_of_group first_near_windows_1 hi (Nat.zero_le i) h0
  · exact block_checked_of_group first_near_windows_2 hi hLo hHi
  · exact block_checked_of_group first_near_windows_3 hi hLo hHi
  · exact block_checked_of_group first_near_windows_4 hi hLo hHi
  · exact block_checked_of_group first_near_windows_5 hi hLo hHi
  · exact block_checked_of_group first_near_windows_6 hi hLo hHi
  · exact block_checked_of_group first_near_windows_7 hi hLo hHi
  · exact block_checked_of_group first_near_windows_8 hi hLo hHi
  · exact block_checked_of_group first_near_windows_9 hi hLo hHi
  · exact block_checked_of_group first_near_windows_10 hi hLo hHi
  · exact block_checked_of_group first_near_windows_11 hi hLo hHi
  · exact block_checked_of_group first_near_windows_12 hi hLo hHi
  · exact block_checked_of_group first_near_windows_13 hi hLo hHi
  · exact block_checked_of_group first_near_windows_14 hi hLo hHi
  · exact block_checked_of_group first_near_windows_15 hi hLo hHi
  · exact block_checked_of_group first_near_windows_16 hi hLo hHi
  · exact block_checked_of_group first_near_windows_17 hi hLo hHi
  · exact block_checked_of_group first_near_windows_18 hi hLo hHi
  · exact block_checked_of_group first_near_windows_19 hi hLo hHi
  · exact block_checked_of_group first_near_windows_20 hi hLo hHi
  · exact block_checked_of_group first_near_windows_21 hi hLo hHi
  · exact block_checked_of_group first_near_windows_22 hi hLo hHi
  · exact block_checked_of_group first_near_windows_23 hi hLo hHi
  · exact block_checked_of_group first_near_windows_24 hi hLo hHi

private theorem first_farther_blocks_checked (i : ℕ)
    (hi : i < (exceptionBlocks 57541523965341613 40509232342592651263).length) :
    seventhBlockWindowCheck 57541523965341613 40509232342592651263 (exceptionBlocks 57541523965341613 40509232342592651263)[i] = true := by
  have hBound : i < 33 := hi
  have hCases : (i < 1) ∨
      (1 ≤ i ∧ i < 2) ∨
      (2 ≤ i ∧ i < 8) ∨
      (8 ≤ i ∧ i < 9) ∨
      (9 ≤ i ∧ i < 10) ∨
      (10 ≤ i ∧ i < 11) ∨
      (11 ≤ i ∧ i < 15) ∨
      (15 ≤ i ∧ i < 17) ∨
      (17 ≤ i ∧ i < 18) ∨
      (18 ≤ i ∧ i < 21) ∨
      (21 ≤ i ∧ i < 23) ∨
      (23 ≤ i ∧ i < 27) ∨
      (27 ≤ i ∧ i < 33) := by omega
  rcases hCases with h0  | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩
  · exact block_checked_of_group first_farther_windows_1 hi (Nat.zero_le i) h0
  · exact block_checked_of_group first_farther_windows_2 hi hLo hHi
  · exact block_checked_of_group first_farther_windows_3 hi hLo hHi
  · exact block_checked_of_group first_farther_windows_4 hi hLo hHi
  · exact block_checked_of_group first_farther_windows_5 hi hLo hHi
  · exact block_checked_of_group first_farther_windows_6 hi hLo hHi
  · exact block_checked_of_group first_farther_windows_7 hi hLo hHi
  · exact block_checked_of_group first_farther_windows_8 hi hLo hHi
  · exact block_checked_of_group first_farther_windows_9 hi hLo hHi
  · exact block_checked_of_group first_farther_windows_10 hi hLo hHi
  · exact block_checked_of_group first_farther_windows_11 hi hLo hHi
  · exact block_checked_of_group first_farther_windows_12 hi hLo hHi
  · exact block_checked_of_group first_farther_windows_13 hi hLo hHi

private theorem second_near_blocks_checked (i : ℕ)
    (hi : i < (exceptionBlocks 57541523968855453 25364273089539473407).length) :
    seventhBlockWindowCheck 57541523968855453 25364273089539473407 (exceptionBlocks 57541523968855453 25364273089539473407)[i] = true := by
  have hBound : i < 44 := hi
  have hCases : (i < 4) ∨
      (4 ≤ i ∧ i < 7) ∨
      (7 ≤ i ∧ i < 11) ∨
      (11 ≤ i ∧ i < 12) ∨
      (12 ≤ i ∧ i < 14) ∨
      (14 ≤ i ∧ i < 16) ∨
      (16 ≤ i ∧ i < 21) ∨
      (21 ≤ i ∧ i < 23) ∨
      (23 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 25) ∨
      (25 ≤ i ∧ i < 28) ∨
      (28 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 39) ∨
      (39 ≤ i ∧ i < 44) := by omega
  rcases hCases with h0  | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩
  · exact block_checked_of_group second_near_windows_1 hi (Nat.zero_le i) h0
  · exact block_checked_of_group second_near_windows_2 hi hLo hHi
  · exact block_checked_of_group second_near_windows_3 hi hLo hHi
  · exact block_checked_of_group second_near_windows_4 hi hLo hHi
  · exact block_checked_of_group second_near_windows_5 hi hLo hHi
  · exact block_checked_of_group second_near_windows_6 hi hLo hHi
  · exact block_checked_of_group second_near_windows_7 hi hLo hHi
  · exact block_checked_of_group second_near_windows_8 hi hLo hHi
  · exact block_checked_of_group second_near_windows_9 hi hLo hHi
  · exact block_checked_of_group second_near_windows_10 hi hLo hHi
  · exact block_checked_of_group second_near_windows_11 hi hLo hHi
  · exact block_checked_of_group second_near_windows_12 hi hLo hHi
  · exact block_checked_of_group second_near_windows_13 hi hLo hHi
  · exact block_checked_of_group second_near_windows_14 hi hLo hHi

private theorem second_farther_blocks_checked (i : ℕ)
    (hi : i < (exceptionBlocks 57541523968855453 40509232342592651263).length) :
    seventhBlockWindowCheck 57541523968855453 40509232342592651263 (exceptionBlocks 57541523968855453 40509232342592651263)[i] = true := by
  have hBound : i < 25 := hi
  have hCases : (i < 2) ∨
      (2 ≤ i ∧ i < 7) ∨
      (7 ≤ i ∧ i < 8) ∨
      (8 ≤ i ∧ i < 13) ∨
      (13 ≤ i ∧ i < 14) ∨
      (14 ≤ i ∧ i < 15) ∨
      (15 ≤ i ∧ i < 19) ∨
      (19 ≤ i ∧ i < 25) := by omega
  rcases hCases with h0  | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩ | ⟨hLo,hHi⟩
  · exact block_checked_of_group second_farther_windows_1 hi (Nat.zero_le i) h0
  · exact block_checked_of_group second_farther_windows_2 hi hLo hHi
  · exact block_checked_of_group second_farther_windows_3 hi hLo hHi
  · exact block_checked_of_group second_farther_windows_4 hi hLo hHi
  · exact block_checked_of_group second_farther_windows_5 hi hLo hHi
  · exact block_checked_of_group second_farther_windows_6 hi hLo hHi
  · exact block_checked_of_group second_farther_windows_7 hi hLo hHi
  · exact block_checked_of_group second_farther_windows_8 hi hLo hHi

/-- The window test holds for every tabulated exceptional fifth prefix. -/
theorem seventh_exception_window_checked {b c : ℕ} {row : SeventhCutoffRow}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hRow : row ∈ exceptionPrefixes b c) :
    seventhWindowEmpty b c row.p row.q row.r row.s row.t row.gap
      (max row.t row.floor) row.critical = true := by
  change row ∈ (exceptionBlocks b c).flatMap SeventhExceptionBlock.rows at hRow
  obtain ⟨block, hBlock, hRowInBlock⟩ := List.mem_flatMap.mp hRow
  obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hBlock
  have hChecked : seventhBlockWindowCheck b c (exceptionBlocks b c)[i] = true := by
    simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact first_near_blocks_checked i hi
    · exact first_farther_blocks_checked i hi
    · exact second_near_blocks_checked i hi
    · exact second_farther_blocks_checked i hi
  rw [hAt] at hChecked
  exact List.all_eq_true.mp hChecked row hRowInBlock

end OMA.Erdos1052Z11NearExactTenSeventhWindowChecks
