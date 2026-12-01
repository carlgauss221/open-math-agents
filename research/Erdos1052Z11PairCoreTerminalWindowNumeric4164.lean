import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part00
import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part01
import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part02
import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part03
import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part04
import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part05
import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part06
import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part07
import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part08
import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part09
import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part10
import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part11
import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part12
import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part13
import Erdos1052Z11PairCoreTerminalWindowNumeric4164Part14

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11PairCoreSuccessorData2446
open private coreTerminalBlocks exteriorTerminalBlocks mixedTerminalBlocks from
  Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

set_option exponentiation.threshold 5000

private theorem terminal_blocks_checked_4164 {bases : List ℕ}
    (hBases : bases ∈ pairCoreTerminalBaseBlocks2446) :
    ∃ overrides, checkPairCoreTerminalBases2446 4164 540944073740910494072769082399381973166 overrides bases = true := by
  simp only [pairCoreTerminalBaseBlocks2446, coreTerminalBlocks, exteriorTerminalBlocks,
    mixedTerminalBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_assoc] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_block_checked_4164_0
  · exact terminal_block_checked_4164_1
  · exact terminal_block_checked_4164_2
  · exact terminal_block_checked_4164_3
  · exact terminal_block_checked_4164_4
  · exact terminal_block_checked_4164_5
  · exact terminal_block_checked_4164_6
  · exact terminal_block_checked_4164_7
  · exact terminal_block_checked_4164_8
  · exact terminal_block_checked_4164_9
  · exact terminal_block_checked_4164_10
  · exact terminal_block_checked_4164_11
  · exact terminal_block_checked_4164_12
  · exact terminal_block_checked_4164_13
  · exact terminal_block_checked_4164_14
  · exact terminal_block_checked_4164_15
  · exact terminal_block_checked_4164_16
  · exact terminal_block_checked_4164_17
  · exact terminal_block_checked_4164_18
  · exact terminal_block_checked_4164_19
  · exact terminal_block_checked_4164_20
  · exact terminal_block_checked_4164_21
  · exact terminal_block_checked_4164_22
  · exact terminal_block_checked_4164_23
  · exact terminal_block_checked_4164_24
  · exact terminal_block_checked_4164_25
  · exact terminal_block_checked_4164_26
  · exact terminal_block_checked_4164_27
  · exact terminal_block_checked_4164_28
  · exact terminal_block_checked_4164_29
  · exact terminal_block_checked_4164_30
  · exact terminal_block_checked_4164_31
  · exact terminal_block_checked_4164_32
  · exact terminal_block_checked_4164_33
  · exact terminal_block_checked_4164_34
  · exact terminal_block_checked_4164_35
  · exact terminal_block_checked_4164_36
  · exact terminal_block_checked_4164_37
  · exact terminal_block_checked_4164_38
  · exact terminal_block_checked_4164_39
  · exact terminal_block_checked_4164_40
  · exact terminal_block_checked_4164_41
  · exact terminal_block_checked_4164_42
  · exact terminal_block_checked_4164_43
  · exact terminal_block_checked_4164_44
  · exact terminal_block_checked_4164_45
  · exact terminal_block_checked_4164_46
  · exact terminal_block_checked_4164_47
  · exact terminal_block_checked_4164_48
  · exact terminal_block_checked_4164_49
  · exact terminal_block_checked_4164_50
  · exact terminal_block_checked_4164_51
  · exact terminal_block_checked_4164_52
  · exact terminal_block_checked_4164_53
  · exact terminal_block_checked_4164_54
  · exact terminal_block_checked_4164_55
  · exact terminal_block_checked_4164_56
  · exact terminal_block_checked_4164_57
  · exact terminal_block_checked_4164_58
  · exact terminal_block_checked_4164_59
  · exact terminal_block_checked_4164_60
  · exact terminal_block_checked_4164_61
  · exact terminal_block_checked_4164_62
  · exact terminal_block_checked_4164_63
  · exact terminal_block_checked_4164_64
  · exact terminal_block_checked_4164_65
  · exact terminal_block_checked_4164_66
  · exact terminal_block_checked_4164_67
  · exact terminal_block_checked_4164_68
  · exact terminal_block_checked_4164_69
  · exact terminal_block_checked_4164_70
  · exact terminal_block_checked_4164_71

theorem no_pair_core_terminal_candidate_4164 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4164)
    (hr : r = 2 ^ 4164 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  rw [pair_core_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  obtain ⟨_, hChecked⟩ := terminal_blocks_checked_4164 hBases
  have hCapEq : oddPartLimit2446 4164 = 540944073740910494072769082399381973166 := by decide +kernel
  exact pair_core_terminal_window_of_checked_block hCapEq hChecked hj hMem hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms no_pair_core_terminal_candidate_4164

end OMA.Erdos1052Z11PairCoreTerminalWindow
