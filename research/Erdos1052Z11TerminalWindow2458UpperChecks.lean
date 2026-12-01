import Erdos1052Z11TerminalWindow2458UpperBlocks
import Erdos1052Z11TerminalWindow2458UpperRowsPart000
import Erdos1052Z11TerminalWindow2458UpperRowsPart001
import Erdos1052Z11TerminalWindow2458UpperRowsPart002
import Erdos1052Z11TerminalWindow2458UpperRowsPart003
import Erdos1052Z11TerminalWindow2458UpperRowsPart004
import Erdos1052Z11TerminalWindow2458UpperRowsPart005
import Erdos1052Z11TerminalWindow2458UpperRowsPart006
import Erdos1052Z11TerminalWindow2458UpperRowsPart007
import Erdos1052Z11TerminalWindow2458UpperRowsPart008
import Erdos1052Z11TerminalWindow2458UpperRowsPart009
import Erdos1052Z11TerminalWindow2458UpperRowsPart010
import Erdos1052Z11TerminalWindow2458UpperRowsPart011
import Erdos1052Z11TerminalWindow2458UpperRowsPart012
import Erdos1052Z11TerminalWindow2458UpperRowsPart013
import Erdos1052Z11TerminalWindow2458UpperRowsPart014
import Erdos1052Z11TerminalWindow2458UpperRowsPart015
import Erdos1052Z11TerminalWindow2458UpperRowsPart016
import Erdos1052Z11TerminalWindow2458UpperRowsPart017
import Erdos1052Z11TerminalWindow2458UpperRowsPart018
import Erdos1052Z11TerminalWindow2458UpperRowsPart019
import Erdos1052Z11TerminalWindow2458UpperRowsPart020
import Erdos1052Z11TerminalWindow2458UpperRowsPart021
import Erdos1052Z11TerminalWindow2458UpperRowsPart022
import Erdos1052Z11TerminalWindow2458UpperRowsPart023
import Erdos1052Z11TerminalWindow2458UpperRowsPart024
import Erdos1052Z11TerminalWindow2458UpperRowsPart025
import Erdos1052Z11TerminalWindow2458UpperRowsPart026
import Erdos1052Z11TerminalWindow2458UpperRowsPart027
import Erdos1052Z11TerminalWindow2458UpperRowsPart028
import Erdos1052Z11TerminalWindow2458UpperRowsPart029
import Erdos1052Z11TerminalWindow2458UpperRowsPart030
import Erdos1052Z11TerminalWindow2458UpperRowsPart031
import Erdos1052Z11TerminalWindow2458UpperRowsPart032
import Erdos1052Z11TerminalWindow2458UpperRowsPart033
import Erdos1052Z11TerminalWindow2458UpperRowsPart034
import Erdos1052Z11TerminalWindow2458UpperRowsPart035
import Erdos1052Z11TerminalWindow2458UpperRowsPart036
import Erdos1052Z11TerminalWindow2458UpperRowsPart037
import Erdos1052Z11TerminalWindow2458UpperRowsPart038
import Erdos1052Z11TerminalWindow2458UpperRowsPart039

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446
open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2458 oddPartLimit2458)

set_option maxRecDepth 24000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 5000

private theorem terminal_active_upper_blocks_checked_4190 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 250819147914322266456142728877831921) :
    ∃ overrides, checkTerminalBases2458 4190 250819147914322266456142728877831921 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock2,
      pairCoreTerminalBaseBlock3, pairCoreTerminalBaseBlock4, pairCoreTerminalBaseBlock5,
      pairCoreTerminalBaseBlock6, pairCoreTerminalBaseBlock7, pairCoreTerminalBaseBlock8,
      pairCoreTerminalBaseBlock9, pairCoreTerminalBaseBlock10, pairCoreTerminalBaseBlock11,
      pairCoreTerminalBaseBlock12, pairCoreTerminalBaseBlock13, pairCoreTerminalBaseBlock14,
      pairCoreTerminalBaseBlock15, pairCoreTerminalBaseBlock16, pairCoreTerminalBaseBlock17,
      pairCoreTerminalBaseBlock18, pairCoreTerminalBaseBlock19, pairCoreTerminalBaseBlock20,
      pairCoreTerminalBaseBlock21, pairCoreTerminalBaseBlock22, pairCoreTerminalBaseBlock23,
      pairCoreTerminalBaseBlock24, pairCoreTerminalBaseBlock25, pairCoreTerminalBaseBlock26,
      pairCoreTerminalBaseBlock27, pairCoreTerminalBaseBlock28, pairCoreTerminalBaseBlock29,
      pairCoreTerminalBaseBlock30, pairCoreTerminalBaseBlock31, pairCoreTerminalBaseBlock32,
      pairCoreTerminalBaseBlock33, pairCoreTerminalBaseBlock51, pairCoreTerminalBaseBlock52,
      pairCoreTerminalBaseBlock53, pairCoreTerminalBaseBlock54, pairCoreTerminalBaseBlock55,
      pairCoreTerminalBaseBlock56, pairCoreTerminalBaseBlock57, pairCoreTerminalBaseBlock58,
      pairCoreTerminalBaseBlock59, pairCoreTerminalBaseBlock60, pairCoreTerminalBaseBlock61,
      pairCoreTerminalBaseBlock62, pairCoreTerminalBaseBlock63, pairCoreTerminalBaseBlock64] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4190_00
  · exact terminal_upper_checked_4190_01
  · exact terminal_upper_checked_4190_02
  · exact terminal_upper_checked_4190_03
  · exact terminal_upper_checked_4190_04
  · exact terminal_upper_checked_4190_05
  · exact terminal_upper_checked_4190_06
  · exact terminal_upper_checked_4190_07
  · exact terminal_upper_checked_4190_08
  · exact terminal_upper_checked_4190_09
  · exact terminal_upper_checked_4190_10
  · exact terminal_upper_checked_4190_11
  · exact terminal_upper_checked_4190_12
  · exact terminal_upper_checked_4190_13
  · exact terminal_upper_checked_4190_14
  · exact terminal_upper_checked_4190_15
  · exact terminal_upper_checked_4190_16
  · exact terminal_upper_checked_4190_17
  · exact terminal_upper_checked_4190_18
  · exact terminal_upper_checked_4190_19
  · exact terminal_upper_checked_4190_20
  · exact terminal_upper_checked_4190_21
  · exact terminal_upper_checked_4190_22
  · exact terminal_upper_checked_4190_23
  · exact terminal_upper_checked_4190_24
  · exact terminal_upper_checked_4190_25
  · exact terminal_upper_checked_4190_26
  · exact terminal_upper_checked_4190_27
  · exact terminal_upper_checked_4190_28
  · exact terminal_upper_checked_4190_29
  · exact terminal_upper_checked_4190_30
  · exact terminal_upper_checked_4190_31
  · exact terminal_upper_checked_4190_32
  · exact terminal_upper_checked_4190_33
  · exact terminal_upper_checked_4190_51
  · exact terminal_upper_checked_4190_52
  · exact terminal_upper_checked_4190_53
  · exact terminal_upper_checked_4190_54
  · exact terminal_upper_checked_4190_55
  · exact terminal_upper_checked_4190_56
  · exact terminal_upper_checked_4190_57
  · exact terminal_upper_checked_4190_58
  · exact terminal_upper_checked_4190_59
  · exact terminal_upper_checked_4190_60
  · exact terminal_upper_checked_4190_61
  · exact terminal_upper_checked_4190_62
  · exact terminal_upper_checked_4190_63
  · exact terminal_upper_checked_4190_64

theorem terminal_candidate_2458_at_4190 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4190)
    (hr : r = 2 ^ 4190 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4190 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4190 = 250819147914322266456142728877831921 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 250819147914322266456142728877831921 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4190 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4190

private theorem terminal_active_upper_blocks_checked_4191 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 125409573957161133228071364438915960) :
    ∃ overrides, checkTerminalBases2458 4191 125409573957161133228071364438915960 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock2,
      pairCoreTerminalBaseBlock3, pairCoreTerminalBaseBlock4, pairCoreTerminalBaseBlock5,
      pairCoreTerminalBaseBlock6, pairCoreTerminalBaseBlock7, pairCoreTerminalBaseBlock8,
      pairCoreTerminalBaseBlock9, pairCoreTerminalBaseBlock10, pairCoreTerminalBaseBlock11,
      pairCoreTerminalBaseBlock12, pairCoreTerminalBaseBlock13, pairCoreTerminalBaseBlock14,
      pairCoreTerminalBaseBlock15, pairCoreTerminalBaseBlock16, pairCoreTerminalBaseBlock17,
      pairCoreTerminalBaseBlock18, pairCoreTerminalBaseBlock19, pairCoreTerminalBaseBlock20,
      pairCoreTerminalBaseBlock21, pairCoreTerminalBaseBlock22, pairCoreTerminalBaseBlock23,
      pairCoreTerminalBaseBlock24, pairCoreTerminalBaseBlock25, pairCoreTerminalBaseBlock26,
      pairCoreTerminalBaseBlock27, pairCoreTerminalBaseBlock28, pairCoreTerminalBaseBlock29,
      pairCoreTerminalBaseBlock30, pairCoreTerminalBaseBlock31, pairCoreTerminalBaseBlock51,
      pairCoreTerminalBaseBlock52, pairCoreTerminalBaseBlock53, pairCoreTerminalBaseBlock54,
      pairCoreTerminalBaseBlock55, pairCoreTerminalBaseBlock56, pairCoreTerminalBaseBlock57,
      pairCoreTerminalBaseBlock58, pairCoreTerminalBaseBlock59, pairCoreTerminalBaseBlock60,
      pairCoreTerminalBaseBlock61, pairCoreTerminalBaseBlock62, pairCoreTerminalBaseBlock63,
      pairCoreTerminalBaseBlock64] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4191_00
  · exact terminal_upper_checked_4191_01
  · exact terminal_upper_checked_4191_02
  · exact terminal_upper_checked_4191_03
  · exact terminal_upper_checked_4191_04
  · exact terminal_upper_checked_4191_05
  · exact terminal_upper_checked_4191_06
  · exact terminal_upper_checked_4191_07
  · exact terminal_upper_checked_4191_08
  · exact terminal_upper_checked_4191_09
  · exact terminal_upper_checked_4191_10
  · exact terminal_upper_checked_4191_11
  · exact terminal_upper_checked_4191_12
  · exact terminal_upper_checked_4191_13
  · exact terminal_upper_checked_4191_14
  · exact terminal_upper_checked_4191_15
  · exact terminal_upper_checked_4191_16
  · exact terminal_upper_checked_4191_17
  · exact terminal_upper_checked_4191_18
  · exact terminal_upper_checked_4191_19
  · exact terminal_upper_checked_4191_20
  · exact terminal_upper_checked_4191_21
  · exact terminal_upper_checked_4191_22
  · exact terminal_upper_checked_4191_23
  · exact terminal_upper_checked_4191_24
  · exact terminal_upper_checked_4191_25
  · exact terminal_upper_checked_4191_26
  · exact terminal_upper_checked_4191_27
  · exact terminal_upper_checked_4191_28
  · exact terminal_upper_checked_4191_29
  · exact terminal_upper_checked_4191_30
  · exact terminal_upper_checked_4191_31
  · exact terminal_upper_checked_4191_51
  · exact terminal_upper_checked_4191_52
  · exact terminal_upper_checked_4191_53
  · exact terminal_upper_checked_4191_54
  · exact terminal_upper_checked_4191_55
  · exact terminal_upper_checked_4191_56
  · exact terminal_upper_checked_4191_57
  · exact terminal_upper_checked_4191_58
  · exact terminal_upper_checked_4191_59
  · exact terminal_upper_checked_4191_60
  · exact terminal_upper_checked_4191_61
  · exact terminal_upper_checked_4191_62
  · exact terminal_upper_checked_4191_63
  · exact terminal_upper_checked_4191_64

theorem terminal_candidate_2458_at_4191 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4191)
    (hr : r = 2 ^ 4191 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4191 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4191 = 125409573957161133228071364438915960 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 125409573957161133228071364438915960 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4191 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4191

private theorem terminal_active_upper_blocks_checked_4192 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 62704786978580566614035682219457980) :
    ∃ overrides, checkTerminalBases2458 4192 62704786978580566614035682219457980 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock2,
      pairCoreTerminalBaseBlock3, pairCoreTerminalBaseBlock4, pairCoreTerminalBaseBlock5,
      pairCoreTerminalBaseBlock6, pairCoreTerminalBaseBlock7, pairCoreTerminalBaseBlock8,
      pairCoreTerminalBaseBlock9, pairCoreTerminalBaseBlock10, pairCoreTerminalBaseBlock11,
      pairCoreTerminalBaseBlock12, pairCoreTerminalBaseBlock13, pairCoreTerminalBaseBlock14,
      pairCoreTerminalBaseBlock15, pairCoreTerminalBaseBlock16, pairCoreTerminalBaseBlock17,
      pairCoreTerminalBaseBlock18, pairCoreTerminalBaseBlock19, pairCoreTerminalBaseBlock20,
      pairCoreTerminalBaseBlock21, pairCoreTerminalBaseBlock22, pairCoreTerminalBaseBlock23,
      pairCoreTerminalBaseBlock24, pairCoreTerminalBaseBlock25, pairCoreTerminalBaseBlock26,
      pairCoreTerminalBaseBlock27, pairCoreTerminalBaseBlock28, pairCoreTerminalBaseBlock29,
      pairCoreTerminalBaseBlock30, pairCoreTerminalBaseBlock51, pairCoreTerminalBaseBlock52,
      pairCoreTerminalBaseBlock53, pairCoreTerminalBaseBlock54, pairCoreTerminalBaseBlock55,
      pairCoreTerminalBaseBlock56, pairCoreTerminalBaseBlock57, pairCoreTerminalBaseBlock58,
      pairCoreTerminalBaseBlock59, pairCoreTerminalBaseBlock60, pairCoreTerminalBaseBlock61,
      pairCoreTerminalBaseBlock62, pairCoreTerminalBaseBlock63] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4192_00
  · exact terminal_upper_checked_4192_01
  · exact terminal_upper_checked_4192_02
  · exact terminal_upper_checked_4192_03
  · exact terminal_upper_checked_4192_04
  · exact terminal_upper_checked_4192_05
  · exact terminal_upper_checked_4192_06
  · exact terminal_upper_checked_4192_07
  · exact terminal_upper_checked_4192_08
  · exact terminal_upper_checked_4192_09
  · exact terminal_upper_checked_4192_10
  · exact terminal_upper_checked_4192_11
  · exact terminal_upper_checked_4192_12
  · exact terminal_upper_checked_4192_13
  · exact terminal_upper_checked_4192_14
  · exact terminal_upper_checked_4192_15
  · exact terminal_upper_checked_4192_16
  · exact terminal_upper_checked_4192_17
  · exact terminal_upper_checked_4192_18
  · exact terminal_upper_checked_4192_19
  · exact terminal_upper_checked_4192_20
  · exact terminal_upper_checked_4192_21
  · exact terminal_upper_checked_4192_22
  · exact terminal_upper_checked_4192_23
  · exact terminal_upper_checked_4192_24
  · exact terminal_upper_checked_4192_25
  · exact terminal_upper_checked_4192_26
  · exact terminal_upper_checked_4192_27
  · exact terminal_upper_checked_4192_28
  · exact terminal_upper_checked_4192_29
  · exact terminal_upper_checked_4192_30
  · exact terminal_upper_checked_4192_51
  · exact terminal_upper_checked_4192_52
  · exact terminal_upper_checked_4192_53
  · exact terminal_upper_checked_4192_54
  · exact terminal_upper_checked_4192_55
  · exact terminal_upper_checked_4192_56
  · exact terminal_upper_checked_4192_57
  · exact terminal_upper_checked_4192_58
  · exact terminal_upper_checked_4192_59
  · exact terminal_upper_checked_4192_60
  · exact terminal_upper_checked_4192_61
  · exact terminal_upper_checked_4192_62
  · exact terminal_upper_checked_4192_63

theorem terminal_candidate_2458_at_4192 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4192)
    (hr : r = 2 ^ 4192 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4192 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4192 = 62704786978580566614035682219457980 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 62704786978580566614035682219457980 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4192 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4192

private theorem terminal_active_upper_blocks_checked_4193 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 31352393489290283307017841109728990) :
    ∃ overrides, checkTerminalBases2458 4193 31352393489290283307017841109728990 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock2,
      pairCoreTerminalBaseBlock3, pairCoreTerminalBaseBlock4, pairCoreTerminalBaseBlock5,
      pairCoreTerminalBaseBlock6, pairCoreTerminalBaseBlock7, pairCoreTerminalBaseBlock8,
      pairCoreTerminalBaseBlock9, pairCoreTerminalBaseBlock10, pairCoreTerminalBaseBlock11,
      pairCoreTerminalBaseBlock12, pairCoreTerminalBaseBlock13, pairCoreTerminalBaseBlock14,
      pairCoreTerminalBaseBlock15, pairCoreTerminalBaseBlock16, pairCoreTerminalBaseBlock17,
      pairCoreTerminalBaseBlock18, pairCoreTerminalBaseBlock19, pairCoreTerminalBaseBlock20,
      pairCoreTerminalBaseBlock21, pairCoreTerminalBaseBlock22, pairCoreTerminalBaseBlock23,
      pairCoreTerminalBaseBlock24, pairCoreTerminalBaseBlock25, pairCoreTerminalBaseBlock26,
      pairCoreTerminalBaseBlock27, pairCoreTerminalBaseBlock28, pairCoreTerminalBaseBlock29,
      pairCoreTerminalBaseBlock51, pairCoreTerminalBaseBlock52, pairCoreTerminalBaseBlock53,
      pairCoreTerminalBaseBlock54, pairCoreTerminalBaseBlock55, pairCoreTerminalBaseBlock56,
      pairCoreTerminalBaseBlock57, pairCoreTerminalBaseBlock58, pairCoreTerminalBaseBlock59,
      pairCoreTerminalBaseBlock60, pairCoreTerminalBaseBlock61, pairCoreTerminalBaseBlock62] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4193_00
  · exact terminal_upper_checked_4193_01
  · exact terminal_upper_checked_4193_02
  · exact terminal_upper_checked_4193_03
  · exact terminal_upper_checked_4193_04
  · exact terminal_upper_checked_4193_05
  · exact terminal_upper_checked_4193_06
  · exact terminal_upper_checked_4193_07
  · exact terminal_upper_checked_4193_08
  · exact terminal_upper_checked_4193_09
  · exact terminal_upper_checked_4193_10
  · exact terminal_upper_checked_4193_11
  · exact terminal_upper_checked_4193_12
  · exact terminal_upper_checked_4193_13
  · exact terminal_upper_checked_4193_14
  · exact terminal_upper_checked_4193_15
  · exact terminal_upper_checked_4193_16
  · exact terminal_upper_checked_4193_17
  · exact terminal_upper_checked_4193_18
  · exact terminal_upper_checked_4193_19
  · exact terminal_upper_checked_4193_20
  · exact terminal_upper_checked_4193_21
  · exact terminal_upper_checked_4193_22
  · exact terminal_upper_checked_4193_23
  · exact terminal_upper_checked_4193_24
  · exact terminal_upper_checked_4193_25
  · exact terminal_upper_checked_4193_26
  · exact terminal_upper_checked_4193_27
  · exact terminal_upper_checked_4193_28
  · exact terminal_upper_checked_4193_29
  · exact terminal_upper_checked_4193_51
  · exact terminal_upper_checked_4193_52
  · exact terminal_upper_checked_4193_53
  · exact terminal_upper_checked_4193_54
  · exact terminal_upper_checked_4193_55
  · exact terminal_upper_checked_4193_56
  · exact terminal_upper_checked_4193_57
  · exact terminal_upper_checked_4193_58
  · exact terminal_upper_checked_4193_59
  · exact terminal_upper_checked_4193_60
  · exact terminal_upper_checked_4193_61
  · exact terminal_upper_checked_4193_62

theorem terminal_candidate_2458_at_4193 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4193)
    (hr : r = 2 ^ 4193 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4193 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4193 = 31352393489290283307017841109728990 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 31352393489290283307017841109728990 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4193 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4193

private theorem terminal_active_upper_blocks_checked_4194 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 1498577642433088397646379865942361) :
    ∃ overrides, checkTerminalBases2458 4194 1498577642433088397646379865942361 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock2,
      pairCoreTerminalBaseBlock4, pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6,
      pairCoreTerminalBaseBlock7, pairCoreTerminalBaseBlock8, pairCoreTerminalBaseBlock9,
      pairCoreTerminalBaseBlock10, pairCoreTerminalBaseBlock11, pairCoreTerminalBaseBlock12,
      pairCoreTerminalBaseBlock13, pairCoreTerminalBaseBlock14, pairCoreTerminalBaseBlock15,
      pairCoreTerminalBaseBlock16, pairCoreTerminalBaseBlock17, pairCoreTerminalBaseBlock18,
      pairCoreTerminalBaseBlock19, pairCoreTerminalBaseBlock20, pairCoreTerminalBaseBlock21,
      pairCoreTerminalBaseBlock22, pairCoreTerminalBaseBlock23, pairCoreTerminalBaseBlock51,
      pairCoreTerminalBaseBlock52, pairCoreTerminalBaseBlock53, pairCoreTerminalBaseBlock54,
      pairCoreTerminalBaseBlock55, pairCoreTerminalBaseBlock56, pairCoreTerminalBaseBlock57,
      pairCoreTerminalBaseBlock58, pairCoreTerminalBaseBlock59] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4194_00
  · exact terminal_upper_checked_4194_01
  · exact terminal_upper_checked_4194_02
  · exact terminal_upper_checked_4194_04
  · exact terminal_upper_checked_4194_05
  · exact terminal_upper_checked_4194_06
  · exact terminal_upper_checked_4194_07
  · exact terminal_upper_checked_4194_08
  · exact terminal_upper_checked_4194_09
  · exact terminal_upper_checked_4194_10
  · exact terminal_upper_checked_4194_11
  · exact terminal_upper_checked_4194_12
  · exact terminal_upper_checked_4194_13
  · exact terminal_upper_checked_4194_14
  · exact terminal_upper_checked_4194_15
  · exact terminal_upper_checked_4194_16
  · exact terminal_upper_checked_4194_17
  · exact terminal_upper_checked_4194_18
  · exact terminal_upper_checked_4194_19
  · exact terminal_upper_checked_4194_20
  · exact terminal_upper_checked_4194_21
  · exact terminal_upper_checked_4194_22
  · exact terminal_upper_checked_4194_23
  · exact terminal_upper_checked_4194_51
  · exact terminal_upper_checked_4194_52
  · exact terminal_upper_checked_4194_53
  · exact terminal_upper_checked_4194_54
  · exact terminal_upper_checked_4194_55
  · exact terminal_upper_checked_4194_56
  · exact terminal_upper_checked_4194_57
  · exact terminal_upper_checked_4194_58
  · exact terminal_upper_checked_4194_59

theorem terminal_candidate_2458_at_4194 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4194)
    (hr : r = 2 ^ 4194 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4194 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4194 = 1498577642433088397646379865942361 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 1498577642433088397646379865942361 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4194 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4194

private theorem terminal_active_upper_blocks_checked_4195 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 749288821216544198823189932971180) :
    ∃ overrides, checkTerminalBases2458 4195 749288821216544198823189932971180 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock2,
      pairCoreTerminalBaseBlock4, pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6,
      pairCoreTerminalBaseBlock7, pairCoreTerminalBaseBlock8, pairCoreTerminalBaseBlock9,
      pairCoreTerminalBaseBlock10, pairCoreTerminalBaseBlock11, pairCoreTerminalBaseBlock12,
      pairCoreTerminalBaseBlock13, pairCoreTerminalBaseBlock14, pairCoreTerminalBaseBlock15,
      pairCoreTerminalBaseBlock16, pairCoreTerminalBaseBlock17, pairCoreTerminalBaseBlock18,
      pairCoreTerminalBaseBlock19, pairCoreTerminalBaseBlock20, pairCoreTerminalBaseBlock21,
      pairCoreTerminalBaseBlock22, pairCoreTerminalBaseBlock51, pairCoreTerminalBaseBlock52,
      pairCoreTerminalBaseBlock53, pairCoreTerminalBaseBlock54, pairCoreTerminalBaseBlock55,
      pairCoreTerminalBaseBlock56, pairCoreTerminalBaseBlock57, pairCoreTerminalBaseBlock58,
      pairCoreTerminalBaseBlock59] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4195_00
  · exact terminal_upper_checked_4195_01
  · exact terminal_upper_checked_4195_02
  · exact terminal_upper_checked_4195_04
  · exact terminal_upper_checked_4195_05
  · exact terminal_upper_checked_4195_06
  · exact terminal_upper_checked_4195_07
  · exact terminal_upper_checked_4195_08
  · exact terminal_upper_checked_4195_09
  · exact terminal_upper_checked_4195_10
  · exact terminal_upper_checked_4195_11
  · exact terminal_upper_checked_4195_12
  · exact terminal_upper_checked_4195_13
  · exact terminal_upper_checked_4195_14
  · exact terminal_upper_checked_4195_15
  · exact terminal_upper_checked_4195_16
  · exact terminal_upper_checked_4195_17
  · exact terminal_upper_checked_4195_18
  · exact terminal_upper_checked_4195_19
  · exact terminal_upper_checked_4195_20
  · exact terminal_upper_checked_4195_21
  · exact terminal_upper_checked_4195_22
  · exact terminal_upper_checked_4195_51
  · exact terminal_upper_checked_4195_52
  · exact terminal_upper_checked_4195_53
  · exact terminal_upper_checked_4195_54
  · exact terminal_upper_checked_4195_55
  · exact terminal_upper_checked_4195_56
  · exact terminal_upper_checked_4195_57
  · exact terminal_upper_checked_4195_58
  · exact terminal_upper_checked_4195_59

theorem terminal_candidate_2458_at_4195 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4195)
    (hr : r = 2 ^ 4195 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4195 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4195 = 749288821216544198823189932971180 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 749288821216544198823189932971180 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4195 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4195

private theorem terminal_active_upper_blocks_checked_4196 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 81133711968270833933695913997828) :
    ∃ overrides, checkTerminalBases2458 4196 81133711968270833933695913997828 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock2,
      pairCoreTerminalBaseBlock4, pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6,
      pairCoreTerminalBaseBlock7, pairCoreTerminalBaseBlock8, pairCoreTerminalBaseBlock9,
      pairCoreTerminalBaseBlock10, pairCoreTerminalBaseBlock11, pairCoreTerminalBaseBlock12,
      pairCoreTerminalBaseBlock13, pairCoreTerminalBaseBlock14, pairCoreTerminalBaseBlock15,
      pairCoreTerminalBaseBlock16, pairCoreTerminalBaseBlock17, pairCoreTerminalBaseBlock18,
      pairCoreTerminalBaseBlock19, pairCoreTerminalBaseBlock51, pairCoreTerminalBaseBlock52,
      pairCoreTerminalBaseBlock53, pairCoreTerminalBaseBlock54, pairCoreTerminalBaseBlock55,
      pairCoreTerminalBaseBlock56] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4196_00
  · exact terminal_upper_checked_4196_01
  · exact terminal_upper_checked_4196_02
  · exact terminal_upper_checked_4196_04
  · exact terminal_upper_checked_4196_05
  · exact terminal_upper_checked_4196_06
  · exact terminal_upper_checked_4196_07
  · exact terminal_upper_checked_4196_08
  · exact terminal_upper_checked_4196_09
  · exact terminal_upper_checked_4196_10
  · exact terminal_upper_checked_4196_11
  · exact terminal_upper_checked_4196_12
  · exact terminal_upper_checked_4196_13
  · exact terminal_upper_checked_4196_14
  · exact terminal_upper_checked_4196_15
  · exact terminal_upper_checked_4196_16
  · exact terminal_upper_checked_4196_17
  · exact terminal_upper_checked_4196_18
  · exact terminal_upper_checked_4196_19
  · exact terminal_upper_checked_4196_51
  · exact terminal_upper_checked_4196_52
  · exact terminal_upper_checked_4196_53
  · exact terminal_upper_checked_4196_54
  · exact terminal_upper_checked_4196_55
  · exact terminal_upper_checked_4196_56

theorem terminal_candidate_2458_at_4196 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4196)
    (hr : r = 2 ^ 4196 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4196 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4196 = 81133711968270833933695913997828 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 81133711968270833933695913997828 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4196 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4196

private theorem terminal_active_upper_blocks_checked_4197 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 40566855984135416966847956998914) :
    ∃ overrides, checkTerminalBases2458 4197 40566855984135416966847956998914 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock2,
      pairCoreTerminalBaseBlock4, pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6,
      pairCoreTerminalBaseBlock7, pairCoreTerminalBaseBlock8, pairCoreTerminalBaseBlock9,
      pairCoreTerminalBaseBlock10, pairCoreTerminalBaseBlock11, pairCoreTerminalBaseBlock12,
      pairCoreTerminalBaseBlock13, pairCoreTerminalBaseBlock14, pairCoreTerminalBaseBlock15,
      pairCoreTerminalBaseBlock16, pairCoreTerminalBaseBlock17, pairCoreTerminalBaseBlock18,
      pairCoreTerminalBaseBlock51, pairCoreTerminalBaseBlock52, pairCoreTerminalBaseBlock53,
      pairCoreTerminalBaseBlock54, pairCoreTerminalBaseBlock55] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4197_00
  · exact terminal_upper_checked_4197_01
  · exact terminal_upper_checked_4197_02
  · exact terminal_upper_checked_4197_04
  · exact terminal_upper_checked_4197_05
  · exact terminal_upper_checked_4197_06
  · exact terminal_upper_checked_4197_07
  · exact terminal_upper_checked_4197_08
  · exact terminal_upper_checked_4197_09
  · exact terminal_upper_checked_4197_10
  · exact terminal_upper_checked_4197_11
  · exact terminal_upper_checked_4197_12
  · exact terminal_upper_checked_4197_13
  · exact terminal_upper_checked_4197_14
  · exact terminal_upper_checked_4197_15
  · exact terminal_upper_checked_4197_16
  · exact terminal_upper_checked_4197_17
  · exact terminal_upper_checked_4197_18
  · exact terminal_upper_checked_4197_51
  · exact terminal_upper_checked_4197_52
  · exact terminal_upper_checked_4197_53
  · exact terminal_upper_checked_4197_54
  · exact terminal_upper_checked_4197_55

theorem terminal_candidate_2458_at_4197 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4197)
    (hr : r = 2 ^ 4197 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4197 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4197 = 40566855984135416966847956998914 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 40566855984135416966847956998914 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4197 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4197

private theorem terminal_active_upper_blocks_checked_4198 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 4906783564714628764125317224614) :
    ∃ overrides, checkTerminalBases2458 4198 4906783564714628764125317224614 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock2,
      pairCoreTerminalBaseBlock4, pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6,
      pairCoreTerminalBaseBlock7, pairCoreTerminalBaseBlock8, pairCoreTerminalBaseBlock9,
      pairCoreTerminalBaseBlock10, pairCoreTerminalBaseBlock11, pairCoreTerminalBaseBlock12,
      pairCoreTerminalBaseBlock13, pairCoreTerminalBaseBlock14, pairCoreTerminalBaseBlock15,
      pairCoreTerminalBaseBlock16, pairCoreTerminalBaseBlock51, pairCoreTerminalBaseBlock52,
      pairCoreTerminalBaseBlock53, pairCoreTerminalBaseBlock54] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4198_00
  · exact terminal_upper_checked_4198_01
  · exact terminal_upper_checked_4198_02
  · exact terminal_upper_checked_4198_04
  · exact terminal_upper_checked_4198_05
  · exact terminal_upper_checked_4198_06
  · exact terminal_upper_checked_4198_07
  · exact terminal_upper_checked_4198_08
  · exact terminal_upper_checked_4198_09
  · exact terminal_upper_checked_4198_10
  · exact terminal_upper_checked_4198_11
  · exact terminal_upper_checked_4198_12
  · exact terminal_upper_checked_4198_13
  · exact terminal_upper_checked_4198_14
  · exact terminal_upper_checked_4198_15
  · exact terminal_upper_checked_4198_16
  · exact terminal_upper_checked_4198_51
  · exact terminal_upper_checked_4198_52
  · exact terminal_upper_checked_4198_53
  · exact terminal_upper_checked_4198_54

theorem terminal_candidate_2458_at_4198 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4198)
    (hr : r = 2 ^ 4198 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4198 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4198 = 4906783564714628764125317224614 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 4906783564714628764125317224614 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4198 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4198

private theorem terminal_active_upper_blocks_checked_4199 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 975046958901723867285765800129) :
    ∃ overrides, checkTerminalBases2458 4199 975046958901723867285765800129 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock2,
      pairCoreTerminalBaseBlock4, pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6,
      pairCoreTerminalBaseBlock7, pairCoreTerminalBaseBlock8, pairCoreTerminalBaseBlock9,
      pairCoreTerminalBaseBlock10, pairCoreTerminalBaseBlock11, pairCoreTerminalBaseBlock12,
      pairCoreTerminalBaseBlock13, pairCoreTerminalBaseBlock14, pairCoreTerminalBaseBlock51,
      pairCoreTerminalBaseBlock52, pairCoreTerminalBaseBlock53] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4199_00
  · exact terminal_upper_checked_4199_01
  · exact terminal_upper_checked_4199_02
  · exact terminal_upper_checked_4199_04
  · exact terminal_upper_checked_4199_05
  · exact terminal_upper_checked_4199_06
  · exact terminal_upper_checked_4199_07
  · exact terminal_upper_checked_4199_08
  · exact terminal_upper_checked_4199_09
  · exact terminal_upper_checked_4199_10
  · exact terminal_upper_checked_4199_11
  · exact terminal_upper_checked_4199_12
  · exact terminal_upper_checked_4199_13
  · exact terminal_upper_checked_4199_14
  · exact terminal_upper_checked_4199_51
  · exact terminal_upper_checked_4199_52
  · exact terminal_upper_checked_4199_53

theorem terminal_candidate_2458_at_4199 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4199)
    (hr : r = 2 ^ 4199 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4199 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4199 = 975046958901723867285765800129 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 975046958901723867285765800129 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4199 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4199

private theorem terminal_active_upper_blocks_checked_4200 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 487523479450861933642882900064) :
    ∃ overrides, checkTerminalBases2458 4200 487523479450861933642882900064 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock2,
      pairCoreTerminalBaseBlock4, pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6,
      pairCoreTerminalBaseBlock7, pairCoreTerminalBaseBlock8, pairCoreTerminalBaseBlock9,
      pairCoreTerminalBaseBlock10, pairCoreTerminalBaseBlock11, pairCoreTerminalBaseBlock12,
      pairCoreTerminalBaseBlock13, pairCoreTerminalBaseBlock51, pairCoreTerminalBaseBlock52] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4200_00
  · exact terminal_upper_checked_4200_01
  · exact terminal_upper_checked_4200_02
  · exact terminal_upper_checked_4200_04
  · exact terminal_upper_checked_4200_05
  · exact terminal_upper_checked_4200_06
  · exact terminal_upper_checked_4200_07
  · exact terminal_upper_checked_4200_08
  · exact terminal_upper_checked_4200_09
  · exact terminal_upper_checked_4200_10
  · exact terminal_upper_checked_4200_11
  · exact terminal_upper_checked_4200_12
  · exact terminal_upper_checked_4200_13
  · exact terminal_upper_checked_4200_51
  · exact terminal_upper_checked_4200_52

theorem terminal_candidate_2458_at_4200 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4200)
    (hr : r = 2 ^ 4200 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4200 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4200 = 487523479450861933642882900064 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 487523479450861933642882900064 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4200 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4200

private theorem terminal_active_upper_blocks_checked_4201 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 71478356901401597403979303657) :
    ∃ overrides, checkTerminalBases2458 4201 71478356901401597403979303657 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock2,
      pairCoreTerminalBaseBlock4, pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6,
      pairCoreTerminalBaseBlock7, pairCoreTerminalBaseBlock8, pairCoreTerminalBaseBlock9,
      pairCoreTerminalBaseBlock10, pairCoreTerminalBaseBlock11, pairCoreTerminalBaseBlock12,
      pairCoreTerminalBaseBlock51] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4201_00
  · exact terminal_upper_checked_4201_01
  · exact terminal_upper_checked_4201_02
  · exact terminal_upper_checked_4201_04
  · exact terminal_upper_checked_4201_05
  · exact terminal_upper_checked_4201_06
  · exact terminal_upper_checked_4201_07
  · exact terminal_upper_checked_4201_08
  · exact terminal_upper_checked_4201_09
  · exact terminal_upper_checked_4201_10
  · exact terminal_upper_checked_4201_11
  · exact terminal_upper_checked_4201_12
  · exact terminal_upper_checked_4201_51

theorem terminal_candidate_2458_at_4201 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4201)
    (hr : r = 2 ^ 4201 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4201 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4201 = 71478356901401597403979303657 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 71478356901401597403979303657 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4201 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4201

private theorem terminal_active_upper_blocks_checked_4202 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 35739178450700798701989651828) :
    ∃ overrides, checkTerminalBases2458 4202 35739178450700798701989651828 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock4,
      pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6, pairCoreTerminalBaseBlock7,
      pairCoreTerminalBaseBlock8, pairCoreTerminalBaseBlock9, pairCoreTerminalBaseBlock10,
      pairCoreTerminalBaseBlock11, pairCoreTerminalBaseBlock51] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4202_00
  · exact terminal_upper_checked_4202_01
  · exact terminal_upper_checked_4202_04
  · exact terminal_upper_checked_4202_05
  · exact terminal_upper_checked_4202_06
  · exact terminal_upper_checked_4202_07
  · exact terminal_upper_checked_4202_08
  · exact terminal_upper_checked_4202_09
  · exact terminal_upper_checked_4202_10
  · exact terminal_upper_checked_4202_11
  · exact terminal_upper_checked_4202_51

theorem terminal_candidate_2458_at_4202 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4202)
    (hr : r = 2 ^ 4202 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4202 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4202 = 35739178450700798701989651828 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 35739178450700798701989651828 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4202 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4202

private theorem terminal_active_upper_blocks_checked_4203 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 4669250979244822994765469884) :
    ∃ overrides, checkTerminalBases2458 4203 4669250979244822994765469884 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock4,
      pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6, pairCoreTerminalBaseBlock7,
      pairCoreTerminalBaseBlock8, pairCoreTerminalBaseBlock9] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4203_00
  · exact terminal_upper_checked_4203_01
  · exact terminal_upper_checked_4203_04
  · exact terminal_upper_checked_4203_05
  · exact terminal_upper_checked_4203_06
  · exact terminal_upper_checked_4203_07
  · exact terminal_upper_checked_4203_08
  · exact terminal_upper_checked_4203_09

theorem terminal_candidate_2458_at_4203 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4203)
    (hr : r = 2 ^ 4203 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4203 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4203 = 4669250979244822994765469884 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 4669250979244822994765469884 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4203 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4203

private theorem terminal_active_upper_blocks_checked_4204 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 942366119072911581951330231) :
    ∃ overrides, checkTerminalBases2458 4204 942366119072911581951330231 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock4,
      pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6, pairCoreTerminalBaseBlock7,
      pairCoreTerminalBaseBlock8] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4204_00
  · exact terminal_upper_checked_4204_01
  · exact terminal_upper_checked_4204_04
  · exact terminal_upper_checked_4204_05
  · exact terminal_upper_checked_4204_06
  · exact terminal_upper_checked_4204_07
  · exact terminal_upper_checked_4204_08

theorem terminal_candidate_2458_at_4204 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4204)
    (hr : r = 2 ^ 4204 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4204 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4204 = 942366119072911581951330231 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 942366119072911581951330231 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4204 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4204

private theorem terminal_active_upper_blocks_checked_4205 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 471183059536455790975665115) :
    ∃ overrides, checkTerminalBases2458 4205 471183059536455790975665115 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock4,
      pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6, pairCoreTerminalBaseBlock7,
      pairCoreTerminalBaseBlock8] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4205_00
  · exact terminal_upper_checked_4205_01
  · exact terminal_upper_checked_4205_04
  · exact terminal_upper_checked_4205_05
  · exact terminal_upper_checked_4205_06
  · exact terminal_upper_checked_4205_07
  · exact terminal_upper_checked_4205_08

theorem terminal_candidate_2458_at_4205 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4205)
    (hr : r = 2 ^ 4205 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4205 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4205 = 471183059536455790975665115 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 471183059536455790975665115 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4205 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4205

private theorem terminal_active_upper_blocks_checked_4206 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 235591529768227895487832557) :
    ∃ overrides, checkTerminalBases2458 4206 235591529768227895487832557 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock4,
      pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6, pairCoreTerminalBaseBlock7,
      pairCoreTerminalBaseBlock8] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4206_00
  · exact terminal_upper_checked_4206_01
  · exact terminal_upper_checked_4206_04
  · exact terminal_upper_checked_4206_05
  · exact terminal_upper_checked_4206_06
  · exact terminal_upper_checked_4206_07
  · exact terminal_upper_checked_4206_08

theorem terminal_candidate_2458_at_4206 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4206)
    (hr : r = 2 ^ 4206 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4206 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4206 = 235591529768227895487832557 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 235591529768227895487832557 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4206 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4206

private theorem terminal_active_upper_blocks_checked_4207 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 20412314235487654413639101) :
    ∃ overrides, checkTerminalBases2458 4207 20412314235487654413639101 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock4,
      pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6, pairCoreTerminalBaseBlock7] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4207_00
  · exact terminal_upper_checked_4207_01
  · exact terminal_upper_checked_4207_04
  · exact terminal_upper_checked_4207_05
  · exact terminal_upper_checked_4207_06
  · exact terminal_upper_checked_4207_07

theorem terminal_candidate_2458_at_4207 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4207)
    (hr : r = 2 ^ 4207 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4207 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4207 = 20412314235487654413639101 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 20412314235487654413639101 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4207 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4207

private theorem terminal_active_upper_blocks_checked_4208 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 10206157117743827206819550) :
    ∃ overrides, checkTerminalBases2458 4208 10206157117743827206819550 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock4,
      pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4208_00
  · exact terminal_upper_checked_4208_01
  · exact terminal_upper_checked_4208_04
  · exact terminal_upper_checked_4208_05
  · exact terminal_upper_checked_4208_06

theorem terminal_candidate_2458_at_4208 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4208)
    (hr : r = 2 ^ 4208 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4208 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4208 = 10206157117743827206819550 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 10206157117743827206819550 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4208 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4208

private theorem terminal_active_upper_blocks_checked_4209 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 5103078558871913603409775) :
    ∃ overrides, checkTerminalBases2458 4209 5103078558871913603409775 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock4,
      pairCoreTerminalBaseBlock5, pairCoreTerminalBaseBlock6] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4209_00
  · exact terminal_upper_checked_4209_01
  · exact terminal_upper_checked_4209_04
  · exact terminal_upper_checked_4209_05
  · exact terminal_upper_checked_4209_06

theorem terminal_candidate_2458_at_4209 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4209)
    (hr : r = 2 ^ 4209 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4209 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4209 = 5103078558871913603409775 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 5103078558871913603409775 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4209 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4209

private theorem terminal_active_upper_blocks_checked_4210 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 335124090337766579825721) :
    ∃ overrides, checkTerminalBases2458 4210 335124090337766579825721 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock4,
      pairCoreTerminalBaseBlock5] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4210_00
  · exact terminal_upper_checked_4210_01
  · exact terminal_upper_checked_4210_04
  · exact terminal_upper_checked_4210_05

theorem terminal_candidate_2458_at_4210 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4210)
    (hr : r = 2 ^ 4210 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4210 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4210 = 335124090337766579825721 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 335124090337766579825721 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4210 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4210

private theorem terminal_active_upper_blocks_checked_4211 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 61213990803568349811617) :
    ∃ overrides, checkTerminalBases2458 4211 61213990803568349811617 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock4,
      pairCoreTerminalBaseBlock5] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl
  · exact terminal_upper_checked_4211_00
  · exact terminal_upper_checked_4211_01
  · exact terminal_upper_checked_4211_04
  · exact terminal_upper_checked_4211_05

theorem terminal_candidate_2458_at_4211 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4211)
    (hr : r = 2 ^ 4211 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4211 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4211 = 61213990803568349811617 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 61213990803568349811617 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4211 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4211

private theorem terminal_active_upper_blocks_checked_4212 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 13487076328027502648298) :
    ∃ overrides, checkTerminalBases2458 4212 13487076328027502648298 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock1, pairCoreTerminalBaseBlock4] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl
  · exact terminal_upper_checked_4212_00
  · exact terminal_upper_checked_4212_01
  · exact terminal_upper_checked_4212_04

theorem terminal_candidate_2458_at_4212 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4212)
    (hr : r = 2 ^ 4212 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4212 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4212 = 13487076328027502648298 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 13487076328027502648298 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4212 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4212

private theorem terminal_active_upper_blocks_checked_4213 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 3182876175762955083917) :
    ∃ overrides, checkTerminalBases2458 4213 3182876175762955083917 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock4] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl
  · exact terminal_upper_checked_4213_00
  · exact terminal_upper_checked_4213_04

theorem terminal_candidate_2458_at_4213 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4213)
    (hr : r = 2 ^ 4213 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4213 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4213 = 3182876175762955083917 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 3182876175762955083917 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4213 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4213

private theorem terminal_active_upper_blocks_checked_4214 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 774037518190203848242) :
    ∃ overrides, checkTerminalBases2458 4214 774037518190203848242 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock4] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl
  · exact terminal_upper_checked_4214_00
  · exact terminal_upper_checked_4214_04

theorem terminal_candidate_2458_at_4214 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4214)
    (hr : r = 2 ^ 4214 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4214 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4214 = 774037518190203848242 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 774037518190203848242 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4214 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4214

private theorem terminal_active_upper_blocks_checked_4215 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 190908469757492848934) :
    ∃ overrides, checkTerminalBases2458 4215 190908469757492848934 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock4] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl
  · exact terminal_upper_checked_4215_00
  · exact terminal_upper_checked_4215_04

theorem terminal_candidate_2458_at_4215 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4215)
    (hr : r = 2 ^ 4215 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4215 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4215 = 190908469757492848934 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 190908469757492848934 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4215 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4215

private theorem terminal_active_upper_blocks_checked_4216 {bases : List ℕ}
    (hBases : bases ∈ activeUpperBlocks2458 47408514614843048620) :
    ∃ overrides, checkTerminalBases2458 4216 47408514614843048620 overrides bases = true := by
  change bases ∈ [pairCoreTerminalBaseBlock0, pairCoreTerminalBaseBlock4] at hBases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl
  · exact terminal_upper_checked_4216_00
  · exact terminal_upper_checked_4216_04

theorem terminal_candidate_2458_at_4216 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4216)
    (hr : r = 2 ^ 4216 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4216 = 4198 ∧ 11 ^ j * A = 1331 := by
  have hCapEq : oddPartLimit2458 4216 = 47408514614843048620 := by decide +kernel
  have hEleven : 1 ≤ (11 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hBaseLe : A ≤ 47408514614843048620 := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hEleven).trans (hCapEq ▸ hCap)
  obtain ⟨bases, hActive, hInside⟩ := active_upper_block_mem2458 hA hBaseLe
  obtain ⟨_, hChecked⟩ := terminal_active_upper_blocks_checked_4216 hActive
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hInside hCap hr hPrime
    hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4216

/-- The upper window leaves only the exceptional weight and odd part. -/
theorem terminal_candidate_2458_upper {w j A r y d : ℕ}
    (hLo : 4190 ≤ w) (hHi : w ≤ 4216)
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 w)
    (hr : r = 2 ^ w * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    w = 4198 ∧ 11 ^ j * A = 1331 := by
  have hWeights : w = 4190 ∨ w = 4191 ∨ w = 4192 ∨ w = 4193 ∨ w = 4194 ∨ w = 4195 ∨ w = 4196 ∨
      w = 4197 ∨ w = 4198 ∨ w = 4199 ∨ w = 4200 ∨ w = 4201 ∨ w = 4202 ∨ w = 4203 ∨
      w = 4204 ∨ w = 4205 ∨ w = 4206 ∨ w = 4207 ∨ w = 4208 ∨ w = 4209 ∨ w = 4210 ∨
      w = 4211 ∨ w = 4212 ∨ w = 4213 ∨ w = 4214 ∨ w = 4215 ∨ w = 4216 := by omega
  rcases hWeights with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_candidate_2458_at_4190 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4191 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4192 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4193 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4194 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4195 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4196 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4197 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4198 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4199 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4200 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4201 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4202 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4203 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4204 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4205 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4206 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4207 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4208 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4209 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4210 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4211 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4212 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4213 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4214 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4215 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact terminal_candidate_2458_at_4216 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod

#print axioms terminal_candidate_2458_upper

end OMA.Erdos1052Z11TerminalWindowAt2458
