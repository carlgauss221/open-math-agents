import Erdos1052Z11TerminalResidueFilter4009
import Erdos1052Z11TerminalOddPartMod1181

namespace OMA.Erdos1052Z11TerminalResidueFilter4009

open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11TerminalOddPartMod1181
  (terminalCorrectionIndex1181 terminal_correction_index_reduce_q terminalOddPartLimit1181
    terminal_odd_part_le_at_2362_mod1181)

set_option exponentiation.threshold 9000

/-- Check each entry of a residue row using only reduced inputs. -/
def terminalCorrectionRowChecked4009 (w : ℕ) : Bool :=
  let M := (2 : ℕ) ^ w
  let c0 := M - elevenSeed2362 % M
  let row := terminalPackedCorrectionRow4009 w
  (List.range 1181).all fun b =>
    decide ((row >>> (11 * b)) % 2048 = terminalCorrectionIndex1181 (M % 1181) (c0 % 1181) b)

private theorem terminal_index_reduce_inputs (M c0 q : ℕ) :
    terminalCorrectionIndex1181 (M % 1181) (c0 % 1181) (q % 1181) =
      terminalCorrectionIndex1181 M c0 q := by
  have hM : ((M % 1181 : ℕ) : ZMod 1181) = (M : ZMod 1181) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod _ _)
  have hc0 : ((c0 % 1181 : ℕ) : ZMod 1181) = (c0 : ZMod 1181) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod _ _)
  rw [terminal_correction_index_reduce_q]
  unfold terminalCorrectionIndex1181
  rw [hM, hc0]

private theorem terminal_correction_at_4009_eq {w q : ℕ}
    (hChecked : terminalCorrectionRowChecked4009 w = true) :
    terminalCorrectionAt4009 w q =
      terminalCorrectionIndex1181 (2 ^ w) (2 ^ w - elevenSeed2362 % 2 ^ w) q := by
  have hMem : q % 1181 ∈ List.range 1181 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hEntry := of_decide_eq_true (List.all_eq_true.mp hChecked (q % 1181) hMem)
  exact hEntry.trans (terminal_index_reduce_inputs _ _ _)

/-- A genuine terminal satisfies the residue filter whenever its row is checked. -/
theorem terminal_residue_fits4009_of_row_checked {w r q y d k : ℕ}
    (hChecked : terminalCorrectionRowChecked4009 w = true)
    (hr : 76 ≤ r) (hk : 2 ≤ k) (hy : y + 1 = k * r)
    (hY : elevenSeed2362 = y * d) (hq : r + 1 = 2 ^ w * q)
    (hResidue : 0 < elevenSeed2362 % 2 ^ w) : terminalResidueFits4009 w q := by
  let M := (2 : ℕ) ^ w
  let c0 := M - elevenSeed2362 % M
  let B := 100 * (c0 + M * terminalCorrectionAt4009 w q)
  have hM : 0 < M := Nat.pow_pos (by decide)
  have hc0 : 0 < c0 := Nat.sub_pos_of_lt (Nat.mod_lt _ hM)
  have hB : 0 < B := Nat.mul_pos (by decide) (by omega)
  obtain ⟨hRMod, hCap⟩ := terminal_odd_part_le_at_2362_mod1181 hr hk hy hY hq hResidue
  have hCap' : q ≤ (151 * elevenSeed2362 / B + 1) / M := by
    simpa only [M, B, c0, terminalOddPartLimit1181, terminal_correction_at_4009_eq hChecked] using hCap
  have hScale := (Nat.le_div_iff_mul_le hM).mp hCap'
  change r + 1 = M * q at hq
  rw [Nat.mul_comm q M, ← hq] at hScale
  have hRLe : r ≤ 151 * elevenSeed2362 / B := by omega
  have hrEq : r = nonseedValue2362 w q := by
    change r + 1 = 2 ^ w * q at hq
    rw [nonseedValue2362, ← hq, Nat.add_sub_cancel]
  change nonseedValue2362 w q % 1181 ≠ 0 ∧ nonseedValue2362 w q * B ≤ 151 * elevenSeed2362
  rw [← hrEq]
  exact ⟨hRMod, (Nat.le_div_iff_mul_le hB).mp hRLe⟩

#print axioms terminal_residue_fits4009_of_row_checked

end OMA.Erdos1052Z11TerminalResidueFilter4009
