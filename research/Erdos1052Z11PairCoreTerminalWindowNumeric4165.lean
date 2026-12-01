import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part00
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part01
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part02
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part03
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part04
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part05
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part06
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part07
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part08
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part09
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part10
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part11
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part12
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part13
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part14
import Erdos1052Z11PairCoreTerminalWindowNumeric4165Part15

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11PairCoreSuccessorData2446
open private coreTerminalBlocks exteriorTerminalBlocks mixedTerminalBlocks from
  Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

set_option exponentiation.threshold 5000

private theorem terminal_blocks_checked_4165 {bases : List ℕ}
    (hBases : bases ∈ pairCoreTerminalBaseBlocks2446) :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides bases = true := by
  simp only [pairCoreTerminalBaseBlocks2446, coreTerminalBlocks, exteriorTerminalBlocks,
    mixedTerminalBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_assoc] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_block_checked_4165_0
  · exact terminal_block_checked_4165_1
  · exact terminal_block_checked_4165_2
  · exact terminal_block_checked_4165_3
  · exact terminal_block_checked_4165_4
  · exact terminal_block_checked_4165_5
  · exact terminal_block_checked_4165_6
  · exact terminal_block_checked_4165_7
  · exact terminal_block_checked_4165_8
  · exact terminal_block_checked_4165_9
  · exact terminal_block_checked_4165_10
  · exact terminal_block_checked_4165_11
  · exact terminal_block_checked_4165_12
  · exact terminal_block_checked_4165_13
  · exact terminal_block_checked_4165_14
  · exact terminal_block_checked_4165_15
  · exact terminal_block_checked_4165_16
  · exact terminal_block_checked_4165_17
  · exact terminal_block_checked_4165_18
  · exact terminal_block_checked_4165_19
  · exact terminal_block_checked_4165_20
  · exact terminal_block_checked_4165_21
  · exact terminal_block_checked_4165_22
  · exact terminal_block_checked_4165_23
  · exact terminal_block_checked_4165_24
  · exact terminal_block_checked_4165_25
  · exact terminal_block_checked_4165_26
  · exact terminal_block_checked_4165_27
  · exact terminal_block_checked_4165_28
  · exact terminal_block_checked_4165_29
  · exact terminal_block_checked_4165_30
  · exact terminal_block_checked_4165_31
  · exact terminal_block_checked_4165_32
  · exact terminal_block_checked_4165_33
  · exact terminal_block_checked_4165_34
  · exact terminal_block_checked_4165_35
  · exact terminal_block_checked_4165_36
  · exact terminal_block_checked_4165_37
  · exact terminal_block_checked_4165_38
  · exact terminal_block_checked_4165_39
  · exact terminal_block_checked_4165_40
  · exact terminal_block_checked_4165_41
  · exact terminal_block_checked_4165_42
  · exact terminal_block_checked_4165_43
  · exact terminal_block_checked_4165_44
  · exact terminal_block_checked_4165_45
  · exact terminal_block_checked_4165_46
  · exact terminal_block_checked_4165_47
  · exact terminal_block_checked_4165_48
  · exact terminal_block_checked_4165_49
  · exact terminal_block_checked_4165_50
  · exact terminal_block_checked_4165_51
  · exact terminal_block_checked_4165_52
  · exact terminal_block_checked_4165_53
  · exact terminal_block_checked_4165_54
  · exact terminal_block_checked_4165_55
  · exact terminal_block_checked_4165_56
  · exact terminal_block_checked_4165_57
  · exact terminal_block_checked_4165_58
  · exact terminal_block_checked_4165_59
  · exact terminal_block_checked_4165_60
  · exact terminal_block_checked_4165_61
  · exact terminal_block_checked_4165_62
  · exact terminal_block_checked_4165_63
  · exact terminal_block_checked_4165_64
  · exact terminal_block_checked_4165_65
  · exact terminal_block_checked_4165_66
  · exact terminal_block_checked_4165_67
  · exact terminal_block_checked_4165_68
  · exact terminal_block_checked_4165_69
  · exact terminal_block_checked_4165_70
  · exact terminal_block_checked_4165_71

theorem no_pair_core_terminal_candidate_4165 {j A r y d : ℕ}
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4165)
    (hr : r = 2 ^ 4165 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  rw [pair_core_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  obtain ⟨_, hChecked⟩ := terminal_blocks_checked_4165 hBases
  have hCapEq : oddPartLimit2446 4165 = 97384179136880779306576360836238548008 := by decide +kernel
  exact pair_core_terminal_window_of_checked_block hCapEq hChecked hj hMem hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms no_pair_core_terminal_candidate_4165

end OMA.Erdos1052Z11PairCoreTerminalWindow
