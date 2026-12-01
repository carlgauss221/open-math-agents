import Erdos1052Z11TerminalWindow2458LowerChecks4188Part00
import Erdos1052Z11TerminalWindow2458LowerChecks4188Part01
import Erdos1052Z11TerminalWindow2458LowerChecks4188Part02
import Erdos1052Z11TerminalWindow2458LowerChecks4188Part03
import Erdos1052Z11TerminalWindow2458LowerChecks4188Part04
import Erdos1052Z11TerminalWindow2458LowerChecks4188Part05
import Erdos1052Z11TerminalWindow2458LowerChecks4188Part06
import Erdos1052Z11TerminalWindow2458LowerChecks4188Part07
import Erdos1052Z11TerminalWindow2458LowerChecks4188Part08
import Erdos1052Z11TerminalWindow2458LowerChecks4188Part09
import Erdos1052Z11TerminalWindow2458LowerChecks4188Part10

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2458 oddPartLimit2458)
open OMA.Erdos1052Z11PairCoreSuccessorData2446
open private coreTerminalBlocks exteriorTerminalBlocks mixedTerminalBlocks from
  Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

private theorem lower_terminal_blocks_checked_4188 {bases : List ℕ}
    (hBases : bases ∈ pairCoreTerminalBaseBlocks2446) :
    ∃ overrides, checkTerminalBases2458 4188 8874016894289573544158681351299870230 overrides bases = true := by
  simp only [pairCoreTerminalBaseBlocks2446, coreTerminalBlocks, exteriorTerminalBlocks,
    mixedTerminalBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_assoc] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_terminal_block_checked_4188_0
  · exact lower_terminal_block_checked_4188_1
  · exact lower_terminal_block_checked_4188_2
  · exact lower_terminal_block_checked_4188_3
  · exact lower_terminal_block_checked_4188_4
  · exact lower_terminal_block_checked_4188_5
  · exact lower_terminal_block_checked_4188_6
  · exact lower_terminal_block_checked_4188_7
  · exact lower_terminal_block_checked_4188_8
  · exact lower_terminal_block_checked_4188_9
  · exact lower_terminal_block_checked_4188_10
  · exact lower_terminal_block_checked_4188_11
  · exact lower_terminal_block_checked_4188_12
  · exact lower_terminal_block_checked_4188_13
  · exact lower_terminal_block_checked_4188_14
  · exact lower_terminal_block_checked_4188_15
  · exact lower_terminal_block_checked_4188_16
  · exact lower_terminal_block_checked_4188_17
  · exact lower_terminal_block_checked_4188_18
  · exact lower_terminal_block_checked_4188_19
  · exact lower_terminal_block_checked_4188_20
  · exact lower_terminal_block_checked_4188_21
  · exact lower_terminal_block_checked_4188_22
  · exact lower_terminal_block_checked_4188_23
  · exact lower_terminal_block_checked_4188_24
  · exact lower_terminal_block_checked_4188_25
  · exact lower_terminal_block_checked_4188_26
  · exact lower_terminal_block_checked_4188_27
  · exact lower_terminal_block_checked_4188_28
  · exact lower_terminal_block_checked_4188_29
  · exact lower_terminal_block_checked_4188_30
  · exact lower_terminal_block_checked_4188_31
  · exact lower_terminal_block_checked_4188_32
  · exact lower_terminal_block_checked_4188_33
  · exact lower_terminal_block_checked_4188_34
  · exact lower_terminal_block_checked_4188_35
  · exact lower_terminal_block_checked_4188_36
  · exact lower_terminal_block_checked_4188_37
  · exact lower_terminal_block_checked_4188_38
  · exact lower_terminal_block_checked_4188_39
  · exact lower_terminal_block_checked_4188_40
  · exact lower_terminal_block_checked_4188_41
  · exact lower_terminal_block_checked_4188_42
  · exact lower_terminal_block_checked_4188_43
  · exact lower_terminal_block_checked_4188_44
  · exact lower_terminal_block_checked_4188_45
  · exact lower_terminal_block_checked_4188_46
  · exact lower_terminal_block_checked_4188_47
  · exact lower_terminal_block_checked_4188_48
  · exact lower_terminal_block_checked_4188_49
  · exact lower_terminal_block_checked_4188_50
  · exact lower_terminal_block_checked_4188_51
  · exact lower_terminal_block_checked_4188_52
  · exact lower_terminal_block_checked_4188_53
  · exact lower_terminal_block_checked_4188_54
  · exact lower_terminal_block_checked_4188_55
  · exact lower_terminal_block_checked_4188_56
  · exact lower_terminal_block_checked_4188_57
  · exact lower_terminal_block_checked_4188_58
  · exact lower_terminal_block_checked_4188_59
  · exact lower_terminal_block_checked_4188_60
  · exact lower_terminal_block_checked_4188_61
  · exact lower_terminal_block_checked_4188_62
  · exact lower_terminal_block_checked_4188_63
  · exact lower_terminal_block_checked_4188_64
  · exact lower_terminal_block_checked_4188_65
  · exact lower_terminal_block_checked_4188_66
  · exact lower_terminal_block_checked_4188_67
  · exact lower_terminal_block_checked_4188_68
  · exact lower_terminal_block_checked_4188_69
  · exact lower_terminal_block_checked_4188_70
  · exact lower_terminal_block_checked_4188_71

theorem terminal_candidate_2458_at_4188 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4188)
    (hr : r = 2 ^ 4188 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4188 = 4198 ∧ 11 ^ j * A = 1331 := by
  rw [pair_core_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  obtain ⟨_, hChecked⟩ := lower_terminal_blocks_checked_4188 hBases
  have hCapEq : oddPartLimit2458 4188 = 8874016894289573544158681351299870230 := by decide +kernel
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hMem hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4188

end OMA.Erdos1052Z11TerminalWindowAt2458
