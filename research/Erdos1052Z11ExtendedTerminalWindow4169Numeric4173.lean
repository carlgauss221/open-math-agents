import Erdos1052Z11ExtendedTerminalWindow4169Numeric4173Part00
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4173Part01
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4173Part02
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4173Part03
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4173Part04

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11ExtendedSuccessorData2446

set_option exponentiation.threshold 5000

private theorem terminal_blocks_checked_4173 {bases : List ℕ}
    (hBases : bases ∈ extendedTerminalBaseBlocks2446) :
    ∃ overrides, checkExtendedTerminalBases4169 4173 1582784692070660989523386960823696 overrides bases = true := by
  simp only [extendedTerminalBaseBlocks2446, List.mem_cons, List.not_mem_nil, or_false] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact terminal_block_checked_4173_0
  · exact terminal_block_checked_4173_1
  · exact terminal_block_checked_4173_2
  · exact terminal_block_checked_4173_3
  · exact terminal_block_checked_4173_4
  · exact terminal_block_checked_4173_5
  · exact terminal_block_checked_4173_6
  · exact terminal_block_checked_4173_7
  · exact terminal_block_checked_4173_8
  · exact terminal_block_checked_4173_9
  · exact terminal_block_checked_4173_10
  · exact terminal_block_checked_4173_11
  · exact terminal_block_checked_4173_12
  · exact terminal_block_checked_4173_13
  · exact terminal_block_checked_4173_14
  · exact terminal_block_checked_4173_15
  · exact terminal_block_checked_4173_16
  · exact terminal_block_checked_4173_17
  · exact terminal_block_checked_4173_18
  · exact terminal_block_checked_4173_19
  · exact terminal_block_checked_4173_20
  · exact terminal_block_checked_4173_21
  · exact terminal_block_checked_4173_22
  · exact terminal_block_checked_4173_23
  · exact terminal_block_checked_4173_24
  · exact terminal_block_checked_4173_25
  · exact terminal_block_checked_4173_26
  · exact terminal_block_checked_4173_27
  · exact terminal_block_checked_4173_28
  · exact terminal_block_checked_4173_29
  · exact terminal_block_checked_4173_30

theorem no_extended_terminal_4169_candidate_4173 {j A r y d : ℕ}
    (hj : j ≤ 34) (hA : A ∈ extendedTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 4173)
    (hr : r = 2 ^ 4173 * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  rw [extended_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  obtain ⟨_, hChecked⟩ := terminal_blocks_checked_4173 hBases
  have hCapEq : oddPartLimit2446 4173 = 1582784692070660989523386960823696 := by decide +kernel
  exact extended_terminal_window_4169_of_checked_block hCapEq hChecked hj hMem hCap
    hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms no_extended_terminal_4169_candidate_4173

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
