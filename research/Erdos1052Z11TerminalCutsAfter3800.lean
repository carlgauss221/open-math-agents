import Mathlib.Data.Nat.Basic

/-! Terminal residue bounds for the three remaining eleven exponents from 3800 through 3999. -/

namespace OMA.Erdos1052Z11TerminalCutsAfter3800

set_option exponentiation.threshold 10000

def terminalCutAfter3800 : ℕ → ℕ
  | 3862 => 6679
  | 3898 => 6742
  | 3902 => 6748
  | _ => 0

/-- Each remaining eleven exponent has a terminal residue below its cutoff. -/
theorem terminal_cut_after3800 {e : ℕ} (he : e = 3862 ∨ e = 3898 ∨ e = 3902) :
    let k := terminalCutAfter3800 e
    let Y : ℕ := (1 + 11 ^ e) / 122
    let A : ℕ := 2 ^ k
    let B := (Y + A - 5) / (A - 4)
    5 ≤ A ∧ 0 < Y ∧ Y ≤ (A - 4) * B ∧ Y % A + 4 * B < A ∧ k ≤ 6748 := by
  rcases he with rfl | rfl | rfl <;> decide +kernel

#print axioms terminal_cut_after3800

end OMA.Erdos1052Z11TerminalCutsAfter3800
