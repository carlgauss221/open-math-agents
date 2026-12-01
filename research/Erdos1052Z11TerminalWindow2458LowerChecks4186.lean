import Erdos1052Z11TerminalWindow2458LowerChecks4186Part00
import Erdos1052Z11TerminalWindow2458LowerChecks4186Part01
import Erdos1052Z11TerminalWindow2458LowerChecks4186Part02
import Erdos1052Z11TerminalWindow2458LowerChecks4186Part03
import Erdos1052Z11TerminalWindow2458LowerChecks4186Part04
import Erdos1052Z11TerminalWindow2458LowerChecks4186Part05
import Erdos1052Z11TerminalWindow2458LowerChecks4186Part06
import Erdos1052Z11TerminalWindow2458LowerChecks4186Part07
import Erdos1052Z11TerminalWindow2458LowerChecks4186Part08
import Erdos1052Z11TerminalWindow2458LowerChecks4186Part09
import Erdos1052Z11TerminalWindow2458LowerChecks4186Part10
import Erdos1052Z11TerminalWindow2458LowerChecks4186Part11
import Erdos1052Z11TerminalWindow2458LowerChecks4186Part12
import Erdos1052Z11TerminalWindow2458LowerChecks4186Part13
import Erdos1052Z11TerminalWindow2458LowerChecks4186Part14

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2458 oddPartLimit2458)
open OMA.Erdos1052Z11PairCoreSuccessorData2446
open private coreTerminalBlocks exteriorTerminalBlocks mixedTerminalBlocks from
  Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

private theorem lower_terminal_blocks_checked_4186 {bases : List ℕ}
    (hBases : bases ∈ pairCoreTerminalBaseBlocks2446) :
    ∃ overrides, checkTerminalBases2458 4186 102516590218701708247265623568462455520 overrides bases = true := by
  simp only [pairCoreTerminalBaseBlocks2446, coreTerminalBlocks, exteriorTerminalBlocks,
    mixedTerminalBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_assoc] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_terminal_block_checked_4186_0
  · exact lower_terminal_block_checked_4186_1
  · exact lower_terminal_block_checked_4186_2
  · exact lower_terminal_block_checked_4186_3
  · exact lower_terminal_block_checked_4186_4
  · exact lower_terminal_block_checked_4186_5
  · exact lower_terminal_block_checked_4186_6
  · exact lower_terminal_block_checked_4186_7
  · exact lower_terminal_block_checked_4186_8
  · exact lower_terminal_block_checked_4186_9
  · exact lower_terminal_block_checked_4186_10
  · exact lower_terminal_block_checked_4186_11
  · exact lower_terminal_block_checked_4186_12
  · exact lower_terminal_block_checked_4186_13
  · exact lower_terminal_block_checked_4186_14
  · exact lower_terminal_block_checked_4186_15
  · exact lower_terminal_block_checked_4186_16
  · exact lower_terminal_block_checked_4186_17
  · exact lower_terminal_block_checked_4186_18
  · exact lower_terminal_block_checked_4186_19
  · exact lower_terminal_block_checked_4186_20
  · exact lower_terminal_block_checked_4186_21
  · exact lower_terminal_block_checked_4186_22
  · exact lower_terminal_block_checked_4186_23
  · exact lower_terminal_block_checked_4186_24
  · exact lower_terminal_block_checked_4186_25
  · exact lower_terminal_block_checked_4186_26
  · exact lower_terminal_block_checked_4186_27
  · exact lower_terminal_block_checked_4186_28
  · exact lower_terminal_block_checked_4186_29
  · exact lower_terminal_block_checked_4186_30
  · exact lower_terminal_block_checked_4186_31
  · exact lower_terminal_block_checked_4186_32
  · exact lower_terminal_block_checked_4186_33
  · exact lower_terminal_block_checked_4186_34
  · exact lower_terminal_block_checked_4186_35
  · exact lower_terminal_block_checked_4186_36
  · exact lower_terminal_block_checked_4186_37
  · exact lower_terminal_block_checked_4186_38
  · exact lower_terminal_block_checked_4186_39
  · exact lower_terminal_block_checked_4186_40
  · exact lower_terminal_block_checked_4186_41
  · exact lower_terminal_block_checked_4186_42
  · exact lower_terminal_block_checked_4186_43
  · exact lower_terminal_block_checked_4186_44
  · exact lower_terminal_block_checked_4186_45
  · exact lower_terminal_block_checked_4186_46
  · exact lower_terminal_block_checked_4186_47
  · exact lower_terminal_block_checked_4186_48
  · exact lower_terminal_block_checked_4186_49
  · exact lower_terminal_block_checked_4186_50
  · exact lower_terminal_block_checked_4186_51
  · exact lower_terminal_block_checked_4186_52
  · exact lower_terminal_block_checked_4186_53
  · exact lower_terminal_block_checked_4186_54
  · exact lower_terminal_block_checked_4186_55
  · exact lower_terminal_block_checked_4186_56
  · exact lower_terminal_block_checked_4186_57
  · exact lower_terminal_block_checked_4186_58
  · exact lower_terminal_block_checked_4186_59
  · exact lower_terminal_block_checked_4186_60
  · exact lower_terminal_block_checked_4186_61
  · exact lower_terminal_block_checked_4186_62
  · exact lower_terminal_block_checked_4186_63
  · exact lower_terminal_block_checked_4186_64
  · exact lower_terminal_block_checked_4186_65
  · exact lower_terminal_block_checked_4186_66
  · exact lower_terminal_block_checked_4186_67
  · exact lower_terminal_block_checked_4186_68
  · exact lower_terminal_block_checked_4186_69
  · exact lower_terminal_block_checked_4186_70
  · exact lower_terminal_block_checked_4186_71

theorem terminal_candidate_2458_at_4186 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 4186)
    (hr : r = 2 ^ 4186 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    4186 = 4198 ∧ 11 ^ j * A = 1331 := by
  rw [pair_core_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  obtain ⟨_, hChecked⟩ := lower_terminal_blocks_checked_4186 hBases
  have hCapEq : oddPartLimit2458 4186 = 102516590218701708247265623568462455520 := by decide +kernel
  exact terminal_window_2458_of_checked_block hCapEq hChecked hj hMem hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms terminal_candidate_2458_at_4186

end OMA.Erdos1052Z11TerminalWindowAt2458
