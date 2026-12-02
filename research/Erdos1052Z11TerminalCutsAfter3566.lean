import Mathlib.Data.Nat.Basic

/-! Terminal residue bounds for the three remaining eleven exponents after 3566. -/

namespace OMA.Erdos1052Z11TerminalCutsAfter3566

set_option exponentiation.threshold 10000

def terminalCutAfter3566 : ℕ → ℕ
  | 3722 => 6436
  | 3746 => 6478
  | 3778 => 6534
  | _ => 0

/-- Each remaining eleven exponent has a terminal residue below its cutoff. -/
theorem terminal_cut_after3566 {e : ℕ} (he : e = 3722 ∨ e = 3746 ∨ e = 3778) :
    let k := terminalCutAfter3566 e
    let Y : ℕ := (1 + 11 ^ e) / 122
    let A : ℕ := 2 ^ k
    let B := (Y + A - 5) / (A - 4)
    5 ≤ A ∧ 0 < Y ∧ Y ≤ (A - 4) * B ∧ Y % A + 4 * B < A ∧ k ≤ 6534 := by
  rcases he with rfl | rfl | rfl <;> decide +kernel

#print axioms terminal_cut_after3566

end OMA.Erdos1052Z11TerminalCutsAfter3566
