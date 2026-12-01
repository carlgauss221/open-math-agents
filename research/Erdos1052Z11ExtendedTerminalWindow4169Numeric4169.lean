import Erdos1052Z11ExtendedTerminalWindow4169Numeric4169Part00
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4169Part01
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4169Part02
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4169Part03
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4169Part04
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4169Part05
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4169Part06
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4169Part07

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option exponentiation.threshold 5000

private theorem terminal_blocks_checked_4169 {bases : List ℕ}
    (hBases : bases ∈ extendedTerminalBaseBlocks2446) :
    ∃ overrides, checkExtendedTerminalBases4169 4169 403645816971887345346620433618724178 overrides bases = true := by
  simp only [extendedTerminalBaseBlocks2446, List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_block_checked_4169_0
  · exact terminal_block_checked_4169_1
  · exact terminal_block_checked_4169_2
  · exact terminal_block_checked_4169_3
  · exact terminal_block_checked_4169_4
  · exact terminal_block_checked_4169_5
  · exact terminal_block_checked_4169_6
  · exact terminal_block_checked_4169_7
  · exact terminal_block_checked_4169_8
  · exact terminal_block_checked_4169_9
  · exact terminal_block_checked_4169_10
  · exact terminal_block_checked_4169_11
  · exact terminal_block_checked_4169_12
  · exact terminal_block_checked_4169_13
  · exact terminal_block_checked_4169_14
  · exact terminal_block_checked_4169_15
  · exact terminal_block_checked_4169_16
  · exact terminal_block_checked_4169_17
  · exact terminal_block_checked_4169_18
  · exact terminal_block_checked_4169_19
  · exact terminal_block_checked_4169_20
  · exact terminal_block_checked_4169_21
  · exact terminal_block_checked_4169_22
  · exact terminal_block_checked_4169_23
  · exact terminal_block_checked_4169_24
  · exact terminal_block_checked_4169_25
  · exact terminal_block_checked_4169_26
  · exact terminal_block_checked_4169_27
  · exact terminal_block_checked_4169_28
  · exact terminal_block_checked_4169_29
  · exact terminal_block_checked_4169_30

theorem no_extended_terminal_4169_candidate_4169 {j A r y d : ℕ}
    (hj : j ≤ 34) (hA : A ∈ extendedTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4169)
    (hr : r = 2 ^ 4169 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  rw [extended_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  obtain ⟨_, hChecked⟩ := terminal_blocks_checked_4169 hBases
  have hCapEq : oddPartLimit2446 4169 = 403645816971887345346620433618724178 := by decide +kernel
  exact extended_terminal_window_4169_of_checked_block hCapEq hChecked hj hMem hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms no_extended_terminal_4169_candidate_4169

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
