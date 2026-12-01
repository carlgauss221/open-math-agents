import Erdos1052Z11TerminalWindow2458LowerChecks4187Part00
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part01
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part02
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part03
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part04
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part05
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part06
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part07
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part08
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part09
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part10
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part11
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part12
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part13
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part14
import Erdos1052Z11TerminalWindow2458LowerChecks4187Part15

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2458 oddPartLimit2458)
open OMA.Erdos1052Z11PairCoreSuccessorData2446
open private coreTerminalBlocks exteriorTerminalBlocks mixedTerminalBlocks from
  Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

private theorem lower_terminal_blocks_checked_4187 {bases : List ℕ}
    (hBases : bases ∈ pairCoreTerminalBaseBlocks2446) :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides bases = true := by
  simp only [pairCoreTerminalBaseBlocks2446, coreTerminalBlocks, exteriorTerminalBlocks,
    mixedTerminalBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_assoc] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_terminal_block_checked_4187_0
  · exact lower_terminal_block_checked_4187_1
  · exact lower_terminal_block_checked_4187_2
  · exact lower_terminal_block_checked_4187_3
  · exact lower_terminal_block_checked_4187_4
  · exact lower_terminal_block_checked_4187_5
  · exact lower_terminal_block_checked_4187_6
  · exact lower_terminal_block_checked_4187_7
  · exact lower_terminal_block_checked_4187_8
  · exact lower_terminal_block_checked_4187_9
  · exact lower_terminal_block_checked_4187_10
  · exact lower_terminal_block_checked_4187_11
  · exact lower_terminal_block_checked_4187_12
  · exact lower_terminal_block_checked_4187_13
  · exact lower_terminal_block_checked_4187_14
  · exact lower_terminal_block_checked_4187_15
  · exact lower_terminal_block_checked_4187_16
  · exact lower_terminal_block_checked_4187_17
  · exact lower_terminal_block_checked_4187_18
  · exact lower_terminal_block_checked_4187_19
  · exact lower_terminal_block_checked_4187_20
  · exact lower_terminal_block_checked_4187_21
  · exact lower_terminal_block_checked_4187_22
  · exact lower_terminal_block_checked_4187_23
  · exact lower_terminal_block_checked_4187_24
  · exact lower_terminal_block_checked_4187_25
  · exact lower_terminal_block_checked_4187_26
  · exact lower_terminal_block_checked_4187_27
  · exact lower_terminal_block_checked_4187_28
  · exact lower_terminal_block_checked_4187_29
  · exact lower_terminal_block_checked_4187_30
  · exact lower_terminal_block_checked_4187_31
  · exact lower_terminal_block_checked_4187_32
  · exact lower_terminal_block_checked_4187_33
  · exact lower_terminal_block_checked_4187_34
  · exact lower_terminal_block_checked_4187_35
  · exact lower_terminal_block_checked_4187_36
  · exact lower_terminal_block_checked_4187_37
  · exact lower_terminal_block_checked_4187_38
  · exact lower_terminal_block_checked_4187_39
  · exact lower_terminal_block_checked_4187_40
  · exact lower_terminal_block_checked_4187_41
  · exact lower_terminal_block_checked_4187_42
  · exact lower_terminal_block_checked_4187_43
  · exact lower_terminal_block_checked_4187_44
  · exact lower_terminal_block_checked_4187_45
  · exact lower_terminal_block_checked_4187_46
  · exact lower_terminal_block_checked_4187_47
  · exact lower_terminal_block_checked_4187_48
  · exact lower_terminal_block_checked_4187_49
  · exact lower_terminal_block_checked_4187_50
  · exact lower_terminal_block_checked_4187_51
  · exact lower_terminal_block_checked_4187_52
  · exact lower_terminal_block_checked_4187_53
  · exact lower_terminal_block_checked_4187_54
  · exact lower_terminal_block_checked_4187_55
  · exact lower_terminal_block_checked_4187_56
  · exact lower_terminal_block_checked_4187_57
  · exact lower_terminal_block_checked_4187_58
  · exact lower_terminal_block_checked_4187_59
  · exact lower_terminal_block_checked_4187_60
  · exact lower_terminal_block_checked_4187_61
  · exact lower_terminal_block_checked_4187_62
  · exact lower_terminal_block_checked_4187_63
  · exact lower_terminal_block_checked_4187_64
  · exact lower_terminal_block_checked_4187_65
  · exact lower_terminal_block_checked_4187_66
  · exact lower_terminal_block_checked_4187_67
  · exact lower_terminal_block_checked_4187_68
  · exact lower_terminal_block_checked_4187_69
  · exact lower_terminal_block_checked_4187_70
  · exact lower_terminal_block_checked_4187_71

theorem terminal_candidate_2458_at_4187 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4187)
    (hr : r = 2 ^ 4187 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4187 = 4198 ∧ 11 ^ j * A = 1331 := by
  rw [pair_core_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  obtain ⟨_, hChecked⟩ := lower_terminal_blocks_checked_4187 hBases
  have hCapEq : oddPartLimit2458 4187 = 17748033788579147088317362702599740461 := by decide +kernel
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hMem hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4187

end OMA.Erdos1052Z11TerminalWindowAt2458
