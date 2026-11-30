import Erdos1052Z11NearExactTenSixthWindowChecksFirstSmall1
import Erdos1052Z11NearExactTenSixthWindowChecksFirstSmall2
import Erdos1052Z11NearExactTenSixthWindowChecksFirstSmall3
import Erdos1052Z11NearExactTenSixthWindowChecksFirstSmall4
import Erdos1052Z11NearExactTenSixthWindowChecksFirstSmall5
import Erdos1052Z11NearExactTenSixthWindowChecksFirstSmall6
import Erdos1052Z11NearExactTenSixthWindowChecksFirstSmall7
import Erdos1052Z11NearExactTenSixthWindowChecksFirstLarge1
import Erdos1052Z11NearExactTenSixthWindowChecksFirstLarge2
import Erdos1052Z11NearExactTenSixthWindowChecksFirstLarge3
import Erdos1052Z11NearExactTenSixthWindowChecksFirstLarge4
import Erdos1052Z11NearExactTenSixthWindowChecksSecondSmall1
import Erdos1052Z11NearExactTenSixthWindowChecksSecondSmall2
import Erdos1052Z11NearExactTenSixthWindowChecksSecondSmall3
import Erdos1052Z11NearExactTenSixthWindowChecksSecondSmall4
import Erdos1052Z11NearExactTenSixthWindowChecksSecondSmall5
import Erdos1052Z11NearExactTenSixthWindowChecksSecondLarge1
import Erdos1052Z11NearExactTenSixthWindowChecksSecondLarge2
import Erdos1052Z11NearExactTenSixthWindowChecksSecondLarge3

namespace OMA.Erdos1052Z11NearExactTenSixthWindowChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSixthThresholds (FifthCutoffRow exceptionPrefixes)
open OMA.Erdos1052Z11NearExactTenSixthWindowExclusion (fifthWindowEmpty)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem first_small_windows :
    (exceptionPrefixes 57541523965341613 25364273089539473407).all
      (windowCheck 57541523965341613 25364273089539473407) = true := by
  refine list_all_of_blocks (n := 28) (by decide +kernel) ?_
  intro i hi
  change blockCheck 57541523965341613 25364273089539473407 i = true
  interval_cases i
  · exact first_small_block_0
  · exact first_small_block_1
  · exact first_small_block_2
  · exact first_small_block_3
  · exact first_small_block_4
  · exact first_small_block_5
  · exact first_small_block_6
  · exact first_small_block_7
  · exact first_small_block_8
  · exact first_small_block_9
  · exact first_small_block_10
  · exact first_small_block_11
  · exact first_small_block_12
  · exact first_small_block_13
  · exact first_small_block_14
  · exact first_small_block_15
  · exact first_small_block_16
  · exact first_small_block_17
  · exact first_small_block_18
  · exact first_small_block_19
  · exact first_small_block_20
  · exact first_small_block_21
  · exact first_small_block_22
  · exact first_small_block_23
  · exact first_small_block_24
  · exact first_small_block_25
  · exact first_small_block_26
  · exact first_small_block_27

private theorem first_large_windows :
    (exceptionPrefixes 57541523965341613 40509232342592651263).all
      (windowCheck 57541523965341613 40509232342592651263) = true := by
  refine list_all_of_blocks (n := 15) (by decide +kernel) ?_
  intro i hi
  change blockCheck 57541523965341613 40509232342592651263 i = true
  interval_cases i
  · exact first_large_block_0
  · exact first_large_block_1
  · exact first_large_block_2
  · exact first_large_block_3
  · exact first_large_block_4
  · exact first_large_block_5
  · exact first_large_block_6
  · exact first_large_block_7
  · exact first_large_block_8
  · exact first_large_block_9
  · exact first_large_block_10
  · exact first_large_block_11
  · exact first_large_block_12
  · exact first_large_block_13
  · exact first_large_block_14

private theorem second_small_windows :
    (exceptionPrefixes 57541523968855453 25364273089539473407).all
      (windowCheck 57541523968855453 25364273089539473407) = true := by
  refine list_all_of_blocks (n := 19) (by decide +kernel) ?_
  intro i hi
  change blockCheck 57541523968855453 25364273089539473407 i = true
  interval_cases i
  · exact second_small_block_0
  · exact second_small_block_1
  · exact second_small_block_2
  · exact second_small_block_3
  · exact second_small_block_4
  · exact second_small_block_5
  · exact second_small_block_6
  · exact second_small_block_7
  · exact second_small_block_8
  · exact second_small_block_9
  · exact second_small_block_10
  · exact second_small_block_11
  · exact second_small_block_12
  · exact second_small_block_13
  · exact second_small_block_14
  · exact second_small_block_15
  · exact second_small_block_16
  · exact second_small_block_17
  · exact second_small_block_18

private theorem second_large_windows :
    (exceptionPrefixes 57541523968855453 40509232342592651263).all
      (windowCheck 57541523968855453 40509232342592651263) = true := by
  refine list_all_of_blocks (n := 9) (by decide +kernel) ?_
  intro i hi
  change blockCheck 57541523968855453 40509232342592651263 i = true
  interval_cases i
  · exact second_large_block_0
  · exact second_large_block_1
  · exact second_large_block_2
  · exact second_large_block_3
  · exact second_large_block_4
  · exact second_large_block_5
  · exact second_large_block_6
  · exact second_large_block_7
  · exact second_large_block_8

/-- Every exceptional four-prime prefix passes the fifth-candidate window check. -/
theorem fifth_exception_window_checked {b c : ℕ} {row : FifthCutoffRow}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hRow : row ∈ exceptionPrefixes b c) :
    fifthWindowEmpty b c row.p row.q row.r row.s (max row.s row.floor) row.critical = true := by
  have hbCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  have hcCases : c = 25364273089539473407 ∨ c = 40509232342592651263 := by
    simpa only [closePrimes, Finset.mem_insert, Finset.mem_singleton] using hc
  have hAll : (exceptionPrefixes b c).all (windowCheck b c) = true := by
    rcases hbCases with rfl | rfl
    · rcases hcCases with rfl | rfl
      · exact first_small_windows
      · exact first_large_windows
    · rcases hcCases with rfl | rfl
      · exact second_small_windows
      · exact second_large_windows
  exact List.all_eq_true.mp hAll row hRow

end OMA.Erdos1052Z11NearExactTenSixthWindowChecks
