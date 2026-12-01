import Erdos1052Z11ExtendedTerminalWindow4169Numeric4171Part00
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4171Part01
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4171Part02
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4171Part03
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4171Part04
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4171Part05

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option exponentiation.threshold 5000

private theorem terminal_blocks_checked_4171 {bases : List ℕ}
    (hBases : bases ∈ extendedTerminalBaseBlocks2446) :
    ∃ overrides, checkExtendedTerminalBases4169 4171 19886975936247049156497773771844785 overrides bases = true := by
  simp only [extendedTerminalBaseBlocks2446, List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_block_checked_4171_0
  · exact terminal_block_checked_4171_1
  · exact terminal_block_checked_4171_2
  · exact terminal_block_checked_4171_3
  · exact terminal_block_checked_4171_4
  · exact terminal_block_checked_4171_5
  · exact terminal_block_checked_4171_6
  · exact terminal_block_checked_4171_7
  · exact terminal_block_checked_4171_8
  · exact terminal_block_checked_4171_9
  · exact terminal_block_checked_4171_10
  · exact terminal_block_checked_4171_11
  · exact terminal_block_checked_4171_12
  · exact terminal_block_checked_4171_13
  · exact terminal_block_checked_4171_14
  · exact terminal_block_checked_4171_15
  · exact terminal_block_checked_4171_16
  · exact terminal_block_checked_4171_17
  · exact terminal_block_checked_4171_18
  · exact terminal_block_checked_4171_19
  · exact terminal_block_checked_4171_20
  · exact terminal_block_checked_4171_21
  · exact terminal_block_checked_4171_22
  · exact terminal_block_checked_4171_23
  · exact terminal_block_checked_4171_24
  · exact terminal_block_checked_4171_25
  · exact terminal_block_checked_4171_26
  · exact terminal_block_checked_4171_27
  · exact terminal_block_checked_4171_28
  · exact terminal_block_checked_4171_29
  · exact terminal_block_checked_4171_30

theorem no_extended_terminal_4169_candidate_4171 {j A r y d : ℕ}
    (hj : j ≤ 34) (hA : A ∈ extendedTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4171)
    (hr : r = 2 ^ 4171 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  rw [extended_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  obtain ⟨_, hChecked⟩ := terminal_blocks_checked_4171 hBases
  have hCapEq : oddPartLimit2446 4171 = 19886975936247049156497773771844785 := by decide +kernel
  exact extended_terminal_window_4169_of_checked_block hCapEq hChecked hj hMem hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms no_extended_terminal_4169_candidate_4171

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
