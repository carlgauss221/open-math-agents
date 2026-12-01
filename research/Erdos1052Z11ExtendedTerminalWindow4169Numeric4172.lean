import Erdos1052Z11ExtendedTerminalWindow4169Numeric4172Part00
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4172Part01
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4172Part02
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4172Part03

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option exponentiation.threshold 5000

private theorem terminal_blocks_checked_4172 {bases : List ℕ}
    (hBases : bases ∈ extendedTerminalBaseBlocks2446) :
    ∃ overrides, checkExtendedTerminalBases4169 4172 9943487968123524578248886885922392 overrides bases = true := by
  simp only [extendedTerminalBaseBlocks2446, List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_block_checked_4172_0
  · exact terminal_block_checked_4172_1
  · exact terminal_block_checked_4172_2
  · exact terminal_block_checked_4172_3
  · exact terminal_block_checked_4172_4
  · exact terminal_block_checked_4172_5
  · exact terminal_block_checked_4172_6
  · exact terminal_block_checked_4172_7
  · exact terminal_block_checked_4172_8
  · exact terminal_block_checked_4172_9
  · exact terminal_block_checked_4172_10
  · exact terminal_block_checked_4172_11
  · exact terminal_block_checked_4172_12
  · exact terminal_block_checked_4172_13
  · exact terminal_block_checked_4172_14
  · exact terminal_block_checked_4172_15
  · exact terminal_block_checked_4172_16
  · exact terminal_block_checked_4172_17
  · exact terminal_block_checked_4172_18
  · exact terminal_block_checked_4172_19
  · exact terminal_block_checked_4172_20
  · exact terminal_block_checked_4172_21
  · exact terminal_block_checked_4172_22
  · exact terminal_block_checked_4172_23
  · exact terminal_block_checked_4172_24
  · exact terminal_block_checked_4172_25
  · exact terminal_block_checked_4172_26
  · exact terminal_block_checked_4172_27
  · exact terminal_block_checked_4172_28
  · exact terminal_block_checked_4172_29
  · exact terminal_block_checked_4172_30

theorem no_extended_terminal_4169_candidate_4172 {j A r y d : ℕ}
    (hj : j ≤ 34) (hA : A ∈ extendedTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4172)
    (hr : r = 2 ^ 4172 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  rw [extended_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  obtain ⟨_, hChecked⟩ := terminal_blocks_checked_4172 hBases
  have hCapEq : oddPartLimit2446 4172 = 9943487968123524578248886885922392 := by decide +kernel
  exact extended_terminal_window_4169_of_checked_block hCapEq hChecked hj hMem hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms no_extended_terminal_4169_candidate_4172

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
