import Erdos1052Z11TerminalHeavyWeightsAt2362Checks
import Erdos1052Z11TerminalHeavySupportAt2362
import Erdos1052Z11Weight4048And4049ChecksSoundness
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TerminalHeavyWeightsAt2362

open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11FarTerminalHeavySupportDataAt2362 (farTerminalHeavyMultiplierList)
open OMA.Erdos1052Z11TerminalHeavySupportAt2362 (odd_part_limit_cap_at_2362)
open private no_terminal_of_complement_check from Erdos1052Z11Weight4048And4049ChecksSoundness

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 7000

/-- A terminal in this weight interval cannot supply a heavy exterior
when its odd part has one of the covered multiplier forms. -/
theorem no_terminal_heavy_weight_at_2362 {w j B r y : ℕ}
    (hw : 3995 ≤ w ∧ w ≤ 4035) (hj : j ≤ 22) (hB : B ∈ farTerminalHeavyMultiplierList)
    (hQ : 11 ^ j * B ≤ oddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * B)) (hrMod : r % 3 = 1)
    (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) : False := by
  have hwMem : w ∈ List.range' 3995 41 := List.mem_range'_1.mpr ⟨hw.1, by omega⟩
  have hWeight := List.all_eq_true.mp heavy_terminal_ranges_checked w hwMem
  have hAtB := List.all_eq_true.mp hWeight B hB
  have hCap := (odd_part_limit_cap_at_2362 hw.1).2
  have hLimit : 11 ^ j * B ≤ heavyTerminalOddCapAt2362 w := le_min hQ (hQ.trans hCap)
  have hComp := heavy_terminal_power_checked hAtB (Nat.lt_succ_of_le hj) hLimit (hr ▸ hrMod)
  rw [← hr] at hComp
  exact no_terminal_of_complement_check hComp hy hDvd hSeed

#print axioms no_terminal_heavy_weight_at_2362

end OMA.Erdos1052Z11TerminalHeavyWeightsAt2362
