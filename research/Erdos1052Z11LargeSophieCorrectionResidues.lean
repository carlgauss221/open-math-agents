import Erdos1052Z11NestedSophieDivisibility
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11LargeSophieCorrectionResidues

open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 15000

private def sophieCorrectionCheck353 (start count : ℕ) : Bool :=
  (List.range count).all fun offset =>
    let s := 3067 + 2 * (start + offset)
    decide (sophieMinus s % 11 ^ 353 + 5 * 10 ^ 361 < 11 ^ 353 ∧
      sophiePlus s % 11 ^ 353 + 5 * 10 ^ 361 < 11 ^ 353)

private theorem sophie_correction_block_checked {block : ℕ} (hBlock : block < 44) :
    sophieCorrectionCheck353 (128 * block) (min 128 (5568 - 128 * block)) = true := by
  interval_cases block <;> decide +kernel

/-- Each Sophie factor leaves room for the allowed positive correction modulo `11 ^ 353`. -/
theorem sophie_correction_residue_at_353 {s : ℕ}
    (hsOdd : Odd s) (hsLo : 3066 ≤ s) (hsHi : s ≤ 14202) :
    sophieMinus s % 11 ^ 353 + 5 * 10 ^ 361 < 11 ^ 353 ∧
      sophiePlus s % 11 ^ 353 + 5 * 10 ^ 361 < 11 ^ 353 := by
  let i := (s - 3067) / 2
  have hi : i < 5568 := by dsimp only [i]; omega
  have hsEq : 3067 + 2 * i = s := by
    obtain ⟨a, ha⟩ := hsOdd
    dsimp only [i]
    omega
  let block := i / 128
  let offset := i % 128
  have hBlock : block < 44 := by dsimp only [block]; omega
  have hSplit : 128 * block + offset = i :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div i 128)
  have hOffset : offset < min 128 (5568 - 128 * block) := by
    apply lt_min (Nat.mod_lt _ (by decide : (0 : ℕ) < 128))
    omega
  have hRow := List.all_eq_true.mp (sophie_correction_block_checked hBlock)
    offset (List.mem_range.mpr hOffset)
  change decide
    (sophieMinus (3067 + 2 * (128 * block + offset)) % 11 ^ 353 + 5 * 10 ^ 361 < 11 ^ 353 ∧
      sophiePlus (3067 + 2 * (128 * block + offset)) % 11 ^ 353 + 5 * 10 ^ 361 < 11 ^ 353) = true at hRow
  rw [hSplit, hsEq] at hRow
  exact of_decide_eq_true hRow

/-- A positive correction at most `5 * 10 ^ 361` cannot make either Sophie factor
divisible by `11 ^ 353`. -/
theorem sophie_correction_not_dvd_at_353 {s d : ℕ}
    (hsOdd : Odd s) (hsLo : 3066 ≤ s) (hsHi : s ≤ 14202)
    (hdPos : 0 < d) (hdCap : d ≤ 5 * 10 ^ 361) :
    (¬ 11 ^ 353 ∣ sophieMinus s + d) ∧ (¬ 11 ^ 353 ∣ sophiePlus s + d) := by
  have hNot {F : ℕ} (hF : F % 11 ^ 353 + 5 * 10 ^ 361 < 11 ^ 353) :
      ¬ 11 ^ 353 ∣ F + d := by
    intro hDiv
    have hSum := (Nat.add_le_add_left hdCap (F % 11 ^ 353)).trans_lt hF
    have hdLt := (Nat.le_add_left d _).trans_lt hSum
    have hZero := Nat.dvd_iff_mod_eq_zero.mp hDiv
    rw [Nat.add_mod, Nat.mod_eq_of_lt hdLt, Nat.mod_eq_of_lt hSum] at hZero
    exact (hdPos.trans_le (Nat.le_add_left d _)).ne' hZero
  obtain ⟨hMinus, hPlus⟩ := sophie_correction_residue_at_353 hsOdd hsLo hsHi
  exact ⟨hNot hMinus, hNot hPlus⟩

#print axioms sophie_correction_residue_at_353
#print axioms sophie_correction_not_dvd_at_353

end OMA.Erdos1052Z11LargeSophieCorrectionResidues
