import Mathlib.Tactic.IntervalCases
import Erdos1052Z11DividedLatticeRows3022K1J0
import Erdos1052Z11DividedLatticeRows3022K2J0
import Erdos1052Z11DividedLatticeRows3022K2J1
import Erdos1052Z11DividedLatticeRows3022K3J0
import Erdos1052Z11DividedLatticeRows3022K3J1
import Erdos1052Z11DividedLatticeRows3022K3J2
import Erdos1052Z11DividedLatticeRows3022K4J0
import Erdos1052Z11DividedLatticeRows3022K4J1
import Erdos1052Z11DividedLatticeRows3022K4J2
import Erdos1052Z11DividedLatticeRows3022K4J3
import Erdos1052Z11DividedLatticeRows3022K5J0
import Erdos1052Z11DividedLatticeRows3022K5J1
import Erdos1052Z11DividedLatticeRows3022K5J2
import Erdos1052Z11DividedLatticeRows3022K5J3
import Erdos1052Z11DividedLatticeRows3022K5J4

namespace OMA.Erdos1052Z11DividedLatticeRows3022

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeDataEarly (earlyTerminalOddPartCap)
open OMA.Erdos1052Z11DividedLatticeChecksEarly (checkEarlyDividedTerminalRow)
open OMA.Erdos1052Z11DividedLatticeRows2974 (divided_row_covered_of_range2974)

/-- The largest compatible seed count admits a checked row at every feasible weight. -/
theorem divided_terminal_row_covered3022 {k j w : ℕ}
    (hkLo : 1 ≤ k) (hkHi : k ≤ 5) (hj : j < k)
    (hwLo : terminalWeightFloor2974 k ≤ w) (hwHi : w ≤ 4934) :
    ∃ kMax : ℕ, k ≤ kMax ∧ kMax ≤ 5 ∧ ∃ row : DividedTerminalWeightRow2974,
      row.weight = w ∧ checkEarlyDividedTerminalRow 3022 kMax j row = true := by
  have hwFirst : 4067 ≤ w := by
    interval_cases k <;> simp only [terminalWeightFloor2974] at hwLo <;> omega
  by_cases hBefore4196 : w < 4196
  · have hkBound : k ≤ 1 := by
      interval_cases k <;> simp only [terminalWeightFloor2974] at hwLo <;> omega
    have hjBound : j < 1 := hj.trans_le hkBound
    refine ⟨1, hkBound, by decide, ?_⟩
    interval_cases j
    · exact divided_rows_k1_j0_covered3022 hwFirst hBefore4196
  by_cases hBefore4321 : w < 4321
  · have hkBound : k ≤ 2 := by
      interval_cases k <;> simp only [terminalWeightFloor2974] at hwLo <;> omega
    have hjBound : j < 2 := hj.trans_le hkBound
    refine ⟨2, hkBound, by decide, ?_⟩
    interval_cases j
    · exact divided_rows_k2_j0_covered3022 (Nat.le_of_not_gt hBefore4196) hBefore4321
    · exact divided_rows_k2_j1_covered3022 (Nat.le_of_not_gt hBefore4196) hBefore4321
  by_cases hBefore4450 : w < 4450
  · have hkBound : k ≤ 3 := by
      interval_cases k <;> simp only [terminalWeightFloor2974] at hwLo <;> omega
    have hjBound : j < 3 := hj.trans_le hkBound
    refine ⟨3, hkBound, by decide, ?_⟩
    interval_cases j
    · exact divided_rows_k3_j0_covered3022 (Nat.le_of_not_gt hBefore4321) hBefore4450
    · exact divided_rows_k3_j1_covered3022 (Nat.le_of_not_gt hBefore4321) hBefore4450
    · exact divided_rows_k3_j2_covered3022 (Nat.le_of_not_gt hBefore4321) hBefore4450
  by_cases hBefore4598 : w < 4598
  · have hkBound : k ≤ 4 := by
      interval_cases k <;> simp only [terminalWeightFloor2974] at hwLo <;> omega
    have hjBound : j < 4 := hj.trans_le hkBound
    refine ⟨4, hkBound, by decide, ?_⟩
    interval_cases j
    · exact divided_rows_k4_j0_covered3022 (Nat.le_of_not_gt hBefore4450) hBefore4598
    · exact divided_rows_k4_j1_covered3022 (Nat.le_of_not_gt hBefore4450) hBefore4598
    · exact divided_rows_k4_j2_covered3022 (Nat.le_of_not_gt hBefore4450) hBefore4598
    · exact divided_rows_k4_j3_covered3022 (Nat.le_of_not_gt hBefore4450) hBefore4598
  have hjBound : j < 5 := hj.trans_le hkHi
  refine ⟨5, hkHi, by decide, ?_⟩
  interval_cases j
  · exact divided_rows_k5_j0_covered3022 (Nat.le_of_not_gt hBefore4598) (Nat.lt_succ_of_le hwHi)
  · exact divided_rows_k5_j1_covered3022 (Nat.le_of_not_gt hBefore4598) (Nat.lt_succ_of_le hwHi)
  · exact divided_rows_k5_j2_covered3022 (Nat.le_of_not_gt hBefore4598) (Nat.lt_succ_of_le hwHi)
  · exact divided_rows_k5_j3_covered3022 (Nat.le_of_not_gt hBefore4598) (Nat.lt_succ_of_le hwHi)
  · exact divided_rows_k5_j4_covered3022 (Nat.le_of_not_gt hBefore4598) (Nat.lt_succ_of_le hwHi)

#print axioms divided_terminal_row_covered3022

end OMA.Erdos1052Z11DividedLatticeRows3022
