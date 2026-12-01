import Erdos1052Z11FourCoreTerminalWindowNumeric4166Part00
import Erdos1052Z11FourCoreTerminalWindowNumeric4166Part01
import Erdos1052Z11FourCoreTerminalWindowNumeric4166Part02
import Erdos1052Z11FourCoreTerminalWindowNumeric4166Part03
import Erdos1052Z11FourCoreTerminalWindowNumeric4166Part04
import Erdos1052Z11FourCoreTerminalWindowNumeric4166Part05
import Erdos1052Z11FourCoreTerminalWindowNumeric4166Part06
import Erdos1052Z11FourCoreTerminalWindowNumeric4166Part07
import Erdos1052Z11FourCoreTerminalWindowNumeric4166Part08
import Erdos1052Z11FourCoreTerminalWindowNumeric4166Part09

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option exponentiation.threshold 5000

private theorem terminal_blocks_checked_4166 {bases : List ℕ}
    (hBases : bases ∈ fourCoreTerminalBaseBlocks2446) :
    ∃ overrides, checkFourCoreTerminalBases2446 4166 21357166380855386126069869287334419817 overrides bases = true := by
  simp only [fourCoreTerminalBaseBlocks2446, List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_block_checked_4166_0
  · exact terminal_block_checked_4166_1
  · exact terminal_block_checked_4166_2
  · exact terminal_block_checked_4166_3
  · exact terminal_block_checked_4166_4
  · exact terminal_block_checked_4166_5
  · exact terminal_block_checked_4166_6
  · exact terminal_block_checked_4166_7
  · exact terminal_block_checked_4166_8
  · exact terminal_block_checked_4166_9
  · exact terminal_block_checked_4166_10
  · exact terminal_block_checked_4166_11
  · exact terminal_block_checked_4166_12
  · exact terminal_block_checked_4166_13
  · exact terminal_block_checked_4166_14
  · exact terminal_block_checked_4166_15
  · exact terminal_block_checked_4166_16
  · exact terminal_block_checked_4166_17
  · exact terminal_block_checked_4166_18
  · exact terminal_block_checked_4166_19
  · exact terminal_block_checked_4166_20
  · exact terminal_block_checked_4166_21
  · exact terminal_block_checked_4166_22
  · exact terminal_block_checked_4166_23
  · exact terminal_block_checked_4166_24
  · exact terminal_block_checked_4166_25
  · exact terminal_block_checked_4166_26
  · exact terminal_block_checked_4166_27
  · exact terminal_block_checked_4166_28
  · exact terminal_block_checked_4166_29
  · exact terminal_block_checked_4166_30
  · exact terminal_block_checked_4166_31
  · exact terminal_block_checked_4166_32
  · exact terminal_block_checked_4166_33
  · exact terminal_block_checked_4166_34
  · exact terminal_block_checked_4166_35
  · exact terminal_block_checked_4166_36
  · exact terminal_block_checked_4166_37
  · exact terminal_block_checked_4166_38
  · exact terminal_block_checked_4166_39
  · exact terminal_block_checked_4166_40
  · exact terminal_block_checked_4166_41
  · exact terminal_block_checked_4166_42
  · exact terminal_block_checked_4166_43
  · exact terminal_block_checked_4166_44
  · exact terminal_block_checked_4166_45
  · exact terminal_block_checked_4166_46
  · exact terminal_block_checked_4166_47

theorem no_four_core_terminal_candidate_4166 {j A r y d : ℕ}
    (hj : j ≤ 35) (hA : A ∈ fourCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4166)
    (hr : r = 2 ^ 4166 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  rw [four_core_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  obtain ⟨_, hChecked⟩ := terminal_blocks_checked_4166 hBases
  have hCapEq : oddPartLimit2446 4166 = 21357166380855386126069869287334419817 := by decide +kernel
  exact four_core_terminal_window_of_checked_block hCapEq hChecked hj hMem hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms no_four_core_terminal_candidate_4166

end OMA.Erdos1052Z11FourCoreTerminalWindow
