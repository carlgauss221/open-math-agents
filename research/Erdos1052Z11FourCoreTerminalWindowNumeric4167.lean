import Erdos1052Z11FourCoreTerminalWindowNumeric4167Part00
import Erdos1052Z11FourCoreTerminalWindowNumeric4167Part01
import Erdos1052Z11FourCoreTerminalWindowNumeric4167Part02
import Erdos1052Z11FourCoreTerminalWindowNumeric4167Part03
import Erdos1052Z11FourCoreTerminalWindowNumeric4167Part04
import Erdos1052Z11FourCoreTerminalWindowNumeric4167Part05
import Erdos1052Z11FourCoreTerminalWindowNumeric4167Part06
import Erdos1052Z11FourCoreTerminalWindowNumeric4167Part07
import Erdos1052Z11FourCoreTerminalWindowNumeric4167Part08
import Erdos1052Z11FourCoreTerminalWindowNumeric4167Part09
import Erdos1052Z11FourCoreTerminalWindowNumeric4167Part10

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option exponentiation.threshold 5000

private theorem terminal_blocks_checked_4167 {bases : List ℕ}
    (hBases : bases ∈ fourCoreTerminalBaseBlocks2446) :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides bases = true := by
  simp only [fourCoreTerminalBaseBlocks2446, List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_block_checked_4167_0
  · exact terminal_block_checked_4167_1
  · exact terminal_block_checked_4167_2
  · exact terminal_block_checked_4167_3
  · exact terminal_block_checked_4167_4
  · exact terminal_block_checked_4167_5
  · exact terminal_block_checked_4167_6
  · exact terminal_block_checked_4167_7
  · exact terminal_block_checked_4167_8
  · exact terminal_block_checked_4167_9
  · exact terminal_block_checked_4167_10
  · exact terminal_block_checked_4167_11
  · exact terminal_block_checked_4167_12
  · exact terminal_block_checked_4167_13
  · exact terminal_block_checked_4167_14
  · exact terminal_block_checked_4167_15
  · exact terminal_block_checked_4167_16
  · exact terminal_block_checked_4167_17
  · exact terminal_block_checked_4167_18
  · exact terminal_block_checked_4167_19
  · exact terminal_block_checked_4167_20
  · exact terminal_block_checked_4167_21
  · exact terminal_block_checked_4167_22
  · exact terminal_block_checked_4167_23
  · exact terminal_block_checked_4167_24
  · exact terminal_block_checked_4167_25
  · exact terminal_block_checked_4167_26
  · exact terminal_block_checked_4167_27
  · exact terminal_block_checked_4167_28
  · exact terminal_block_checked_4167_29
  · exact terminal_block_checked_4167_30
  · exact terminal_block_checked_4167_31
  · exact terminal_block_checked_4167_32
  · exact terminal_block_checked_4167_33
  · exact terminal_block_checked_4167_34
  · exact terminal_block_checked_4167_35
  · exact terminal_block_checked_4167_36
  · exact terminal_block_checked_4167_37
  · exact terminal_block_checked_4167_38
  · exact terminal_block_checked_4167_39
  · exact terminal_block_checked_4167_40
  · exact terminal_block_checked_4167_41
  · exact terminal_block_checked_4167_42
  · exact terminal_block_checked_4167_43
  · exact terminal_block_checked_4167_44
  · exact terminal_block_checked_4167_45
  · exact terminal_block_checked_4167_46
  · exact terminal_block_checked_4167_47

theorem no_four_core_terminal_candidate_4167 {j A r y d : ℕ}
    (hj : j ≤ 35) (hA : A ∈ fourCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4167)
    (hr : r = 2 ^ 4167 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  rw [four_core_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  obtain ⟨_, hChecked⟩ := terminal_blocks_checked_4167 hBases
  have hCapEq : oddPartLimit2446 4167 = 5030503003117271691855043444853734954 := by decide +kernel
  exact four_core_terminal_window_of_checked_block hCapEq hChecked hj hMem hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms no_four_core_terminal_candidate_4167

end OMA.Erdos1052Z11FourCoreTerminalWindow
