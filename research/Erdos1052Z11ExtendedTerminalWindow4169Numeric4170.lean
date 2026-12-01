import Erdos1052Z11ExtendedTerminalWindow4169Numeric4170Part00
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4170Part01
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4170Part02
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4170Part03
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4170Part04

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option exponentiation.threshold 5000

private theorem terminal_blocks_checked_4170 {bases : List ℕ}
    (hBases : bases ∈ extendedTerminalBaseBlocks2446) :
    ∃ overrides, checkExtendedTerminalBases4169 4170 85587711659641451755995068730311914 overrides bases = true := by
  simp only [extendedTerminalBaseBlocks2446, List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_block_checked_4170_0
  · exact terminal_block_checked_4170_1
  · exact terminal_block_checked_4170_2
  · exact terminal_block_checked_4170_3
  · exact terminal_block_checked_4170_4
  · exact terminal_block_checked_4170_5
  · exact terminal_block_checked_4170_6
  · exact terminal_block_checked_4170_7
  · exact terminal_block_checked_4170_8
  · exact terminal_block_checked_4170_9
  · exact terminal_block_checked_4170_10
  · exact terminal_block_checked_4170_11
  · exact terminal_block_checked_4170_12
  · exact terminal_block_checked_4170_13
  · exact terminal_block_checked_4170_14
  · exact terminal_block_checked_4170_15
  · exact terminal_block_checked_4170_16
  · exact terminal_block_checked_4170_17
  · exact terminal_block_checked_4170_18
  · exact terminal_block_checked_4170_19
  · exact terminal_block_checked_4170_20
  · exact terminal_block_checked_4170_21
  · exact terminal_block_checked_4170_22
  · exact terminal_block_checked_4170_23
  · exact terminal_block_checked_4170_24
  · exact terminal_block_checked_4170_25
  · exact terminal_block_checked_4170_26
  · exact terminal_block_checked_4170_27
  · exact terminal_block_checked_4170_28
  · exact terminal_block_checked_4170_29
  · exact terminal_block_checked_4170_30

theorem no_extended_terminal_4169_candidate_4170 {j A r y d : ℕ}
    (hj : j ≤ 34) (hA : A ∈ extendedTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4170)
    (hr : r = 2 ^ 4170 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  rw [extended_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  obtain ⟨_, hChecked⟩ := terminal_blocks_checked_4170 hBases
  have hCapEq : oddPartLimit2446 4170 = 85587711659641451755995068730311914 := by decide +kernel
  exact extended_terminal_window_4169_of_checked_block hCapEq hChecked hj hMem hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms no_extended_terminal_4169_candidate_4170

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
