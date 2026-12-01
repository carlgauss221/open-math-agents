import Erdos1052Z11FourCoreTerminalWindowNumeric4168Part00
import Erdos1052Z11FourCoreTerminalWindowNumeric4168Part01
import Erdos1052Z11FourCoreTerminalWindowNumeric4168Part02
import Erdos1052Z11FourCoreTerminalWindowNumeric4168Part03
import Erdos1052Z11FourCoreTerminalWindowNumeric4168Part04
import Erdos1052Z11FourCoreTerminalWindowNumeric4168Part05
import Erdos1052Z11FourCoreTerminalWindowNumeric4168Part06
import Erdos1052Z11FourCoreTerminalWindowNumeric4168Part07
import Erdos1052Z11FourCoreTerminalWindowNumeric4168Part08

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option exponentiation.threshold 5000

private theorem terminal_blocks_checked_4168 {bases : List ℕ}
    (hBases : bases ∈ fourCoreTerminalBaseBlocks2446) :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides bases = true := by
  simp only [fourCoreTerminalBaseBlocks2446, List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_block_checked_4168_0
  · exact terminal_block_checked_4168_1
  · exact terminal_block_checked_4168_2
  · exact terminal_block_checked_4168_3
  · exact terminal_block_checked_4168_4
  · exact terminal_block_checked_4168_5
  · exact terminal_block_checked_4168_6
  · exact terminal_block_checked_4168_7
  · exact terminal_block_checked_4168_8
  · exact terminal_block_checked_4168_9
  · exact terminal_block_checked_4168_10
  · exact terminal_block_checked_4168_11
  · exact terminal_block_checked_4168_12
  · exact terminal_block_checked_4168_13
  · exact terminal_block_checked_4168_14
  · exact terminal_block_checked_4168_15
  · exact terminal_block_checked_4168_16
  · exact terminal_block_checked_4168_17
  · exact terminal_block_checked_4168_18
  · exact terminal_block_checked_4168_19
  · exact terminal_block_checked_4168_20
  · exact terminal_block_checked_4168_21
  · exact terminal_block_checked_4168_22
  · exact terminal_block_checked_4168_23
  · exact terminal_block_checked_4168_24
  · exact terminal_block_checked_4168_25
  · exact terminal_block_checked_4168_26
  · exact terminal_block_checked_4168_27
  · exact terminal_block_checked_4168_28
  · exact terminal_block_checked_4168_29
  · exact terminal_block_checked_4168_30
  · exact terminal_block_checked_4168_31
  · exact terminal_block_checked_4168_32
  · exact terminal_block_checked_4168_33
  · exact terminal_block_checked_4168_34
  · exact terminal_block_checked_4168_35
  · exact terminal_block_checked_4168_36
  · exact terminal_block_checked_4168_37
  · exact terminal_block_checked_4168_38
  · exact terminal_block_checked_4168_39
  · exact terminal_block_checked_4168_40
  · exact terminal_block_checked_4168_41
  · exact terminal_block_checked_4168_42
  · exact terminal_block_checked_4168_43
  · exact terminal_block_checked_4168_44
  · exact terminal_block_checked_4168_45
  · exact terminal_block_checked_4168_46
  · exact terminal_block_checked_4168_47

theorem no_four_core_terminal_candidate_4168 {j A r y d : ℕ}
    (hj : j ≤ 35) (hA : A ∈ fourCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4168)
    (hr : r = 2 ^ 4168 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  rw [four_core_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  obtain ⟨_, hChecked⟩ := terminal_blocks_checked_4168 hBases
  have hCapEq : oddPartLimit2446 4168 = 2515251501558635845927521722426867477 := by decide +kernel
  exact four_core_terminal_window_of_checked_block hCapEq hChecked hj hMem hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms no_four_core_terminal_candidate_4168

end OMA.Erdos1052Z11FourCoreTerminalWindow
