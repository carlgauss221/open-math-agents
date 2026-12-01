import Erdos1052Z11NestedSophieDivisibility
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11ThreeLargeElevenResidueChecks

open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 15000

private def sophieCorrectionCheck190 (start count : ℕ) : Bool :=
  (List.range count).all fun offset =>
    let s := 2503 + 2 * (start + offset)
    decide (sophieMinus s % 11 ^ 190 + 10 ^ 181 < 11 ^ 190 ∧
      sophiePlus s % 11 ^ 190 + 10 ^ 181 < 11 ^ 190)

private theorem sophie_correction_block_checked {block : ℕ} (hBlock : block < 46) :
    sophieCorrectionCheck190 (128 * block) (min 128 (5850 - 128 * block)) = true := by
  interval_cases block <;> decide +kernel

/-- Each Sophie factor leaves room for the allowed positive correction modulo `11 ^ 190`. -/
theorem sophie_correction_residue_at_190 {s : ℕ}
    (hsOdd : Odd s) (hsLo : 2503 ≤ s) (hsHi : s ≤ 14202) :
    sophieMinus s % 11 ^ 190 + 10 ^ 181 < 11 ^ 190 ∧
      sophiePlus s % 11 ^ 190 + 10 ^ 181 < 11 ^ 190 := by
  let i := (s - 2503) / 2
  have hi : i < 5850 := by dsimp only [i]; omega
  have hsEq : 2503 + 2 * i = s := by
    obtain ⟨a, ha⟩ := hsOdd
    dsimp only [i]
    omega
  let block := i / 128
  let offset := i % 128
  have hBlock : block < 46 := by dsimp only [block]; omega
  have hSplit : 128 * block + offset = i :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div i 128)
  have hOffset : offset < min 128 (5850 - 128 * block) := by
    apply lt_min (Nat.mod_lt _ (by decide : (0 : ℕ) < 128))
    omega
  have hRow := List.all_eq_true.mp (sophie_correction_block_checked hBlock)
    offset (List.mem_range.mpr hOffset)
  change decide
    (sophieMinus (2503 + 2 * (128 * block + offset)) % 11 ^ 190 + 10 ^ 181 < 11 ^ 190 ∧
      sophiePlus (2503 + 2 * (128 * block + offset)) % 11 ^ 190 + 10 ^ 181 < 11 ^ 190) = true at hRow
  rw [hSplit, hsEq] at hRow
  exact of_decide_eq_true hRow

/-- A positive correction at most `10 ^ 181` cannot make either Sophie factor
divisible by `11 ^ 190`. -/
theorem sophie_correction_not_dvd_at_190 {s d : ℕ}
    (hsOdd : Odd s) (hsLo : 2503 ≤ s) (hsHi : s ≤ 14202)
    (hdPos : 0 < d) (hdCap : d ≤ 10 ^ 181) :
    (¬ 11 ^ 190 ∣ sophieMinus s + d) ∧ (¬ 11 ^ 190 ∣ sophiePlus s + d) := by
  have hNot {F : ℕ} (hF : F % 11 ^ 190 + 10 ^ 181 < 11 ^ 190) :
      ¬ 11 ^ 190 ∣ F + d := by
    intro hDiv
    have hSum := (Nat.add_le_add_left hdCap (F % 11 ^ 190)).trans_lt hF
    have hdLt := (Nat.le_add_left d _).trans_lt hSum
    have hZero := Nat.dvd_iff_mod_eq_zero.mp hDiv
    rw [Nat.add_mod, Nat.mod_eq_of_lt hdLt, Nat.mod_eq_of_lt hSum] at hZero
    exact (hdPos.trans_le (Nat.le_add_left d _)).ne' hZero
  obtain ⟨hMinus, hPlus⟩ := sophie_correction_residue_at_190 hsOdd hsLo hsHi
  exact ⟨hNot hMinus, hNot hPlus⟩

#print axioms sophie_correction_residue_at_190
#print axioms sophie_correction_not_dvd_at_190

end OMA.Erdos1052Z11ThreeLargeElevenResidueChecks
