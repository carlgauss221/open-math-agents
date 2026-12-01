import Erdos1052Z11TerminalWindow2458LowerChecks4189Part00
import Erdos1052Z11TerminalWindow2458LowerChecks4189Part01
import Erdos1052Z11TerminalWindow2458LowerChecks4189Part02
import Erdos1052Z11TerminalWindow2458LowerChecks4189Part03
import Erdos1052Z11TerminalWindow2458LowerChecks4189Part04
import Erdos1052Z11TerminalWindow2458LowerChecks4189Part05
import Erdos1052Z11TerminalWindow2458LowerChecks4189Part06
import Erdos1052Z11TerminalWindow2458LowerChecks4189Part07
import Erdos1052Z11TerminalWindow2458LowerChecks4189Part08
import Erdos1052Z11TerminalWindow2458LowerChecks4189Part09
import Erdos1052Z11TerminalWindow2458LowerChecks4189Part10
import Erdos1052Z11TerminalWindow2458LowerChecks4189Part11

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2458 oddPartLimit2458)
open OMA.Erdos1052Z11PairCoreSuccessorData2446
open private coreTerminalBlocks exteriorTerminalBlocks mixedTerminalBlocks from
  Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

private theorem lower_terminal_blocks_checked_4189 {bases : List ℕ}
    (hBases : bases ∈ pairCoreTerminalBaseBlocks2446) :
    ∃ overrides, checkTerminalBases2458 4189 1227384230859960044742920734402713544 overrides bases = true := by
  simp only [pairCoreTerminalBaseBlocks2446, coreTerminalBlocks, exteriorTerminalBlocks,
    mixedTerminalBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_assoc] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_terminal_block_checked_4189_0
  · exact lower_terminal_block_checked_4189_1
  · exact lower_terminal_block_checked_4189_2
  · exact lower_terminal_block_checked_4189_3
  · exact lower_terminal_block_checked_4189_4
  · exact lower_terminal_block_checked_4189_5
  · exact lower_terminal_block_checked_4189_6
  · exact lower_terminal_block_checked_4189_7
  · exact lower_terminal_block_checked_4189_8
  · exact lower_terminal_block_checked_4189_9
  · exact lower_terminal_block_checked_4189_10
  · exact lower_terminal_block_checked_4189_11
  · exact lower_terminal_block_checked_4189_12
  · exact lower_terminal_block_checked_4189_13
  · exact lower_terminal_block_checked_4189_14
  · exact lower_terminal_block_checked_4189_15
  · exact lower_terminal_block_checked_4189_16
  · exact lower_terminal_block_checked_4189_17
  · exact lower_terminal_block_checked_4189_18
  · exact lower_terminal_block_checked_4189_19
  · exact lower_terminal_block_checked_4189_20
  · exact lower_terminal_block_checked_4189_21
  · exact lower_terminal_block_checked_4189_22
  · exact lower_terminal_block_checked_4189_23
  · exact lower_terminal_block_checked_4189_24
  · exact lower_terminal_block_checked_4189_25
  · exact lower_terminal_block_checked_4189_26
  · exact lower_terminal_block_checked_4189_27
  · exact lower_terminal_block_checked_4189_28
  · exact lower_terminal_block_checked_4189_29
  · exact lower_terminal_block_checked_4189_30
  · exact lower_terminal_block_checked_4189_31
  · exact lower_terminal_block_checked_4189_32
  · exact lower_terminal_block_checked_4189_33
  · exact lower_terminal_block_checked_4189_34
  · exact lower_terminal_block_checked_4189_35
  · exact lower_terminal_block_checked_4189_36
  · exact lower_terminal_block_checked_4189_37
  · exact lower_terminal_block_checked_4189_38
  · exact lower_terminal_block_checked_4189_39
  · exact lower_terminal_block_checked_4189_40
  · exact lower_terminal_block_checked_4189_41
  · exact lower_terminal_block_checked_4189_42
  · exact lower_terminal_block_checked_4189_43
  · exact lower_terminal_block_checked_4189_44
  · exact lower_terminal_block_checked_4189_45
  · exact lower_terminal_block_checked_4189_46
  · exact lower_terminal_block_checked_4189_47
  · exact lower_terminal_block_checked_4189_48
  · exact lower_terminal_block_checked_4189_49
  · exact lower_terminal_block_checked_4189_50
  · exact lower_terminal_block_checked_4189_51
  · exact lower_terminal_block_checked_4189_52
  · exact lower_terminal_block_checked_4189_53
  · exact lower_terminal_block_checked_4189_54
  · exact lower_terminal_block_checked_4189_55
  · exact lower_terminal_block_checked_4189_56
  · exact lower_terminal_block_checked_4189_57
  · exact lower_terminal_block_checked_4189_58
  · exact lower_terminal_block_checked_4189_59
  · exact lower_terminal_block_checked_4189_60
  · exact lower_terminal_block_checked_4189_61
  · exact lower_terminal_block_checked_4189_62
  · exact lower_terminal_block_checked_4189_63
  · exact lower_terminal_block_checked_4189_64
  · exact lower_terminal_block_checked_4189_65
  · exact lower_terminal_block_checked_4189_66
  · exact lower_terminal_block_checked_4189_67
  · exact lower_terminal_block_checked_4189_68
  · exact lower_terminal_block_checked_4189_69
  · exact lower_terminal_block_checked_4189_70
  · exact lower_terminal_block_checked_4189_71

theorem terminal_candidate_2458_at_4189 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4189)
    (hr : r = 2 ^ 4189 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4189 = 4198 ∧ 11 ^ j * A = 1331 := by
  rw [pair_core_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  obtain ⟨_, hChecked⟩ := lower_terminal_blocks_checked_4189 hBases
  have hCapEq : oddPartLimit2458 4189 = 1227384230859960044742920734402713544 := by decide +kernel
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hMem hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4189

end OMA.Erdos1052Z11TerminalWindowAt2458
