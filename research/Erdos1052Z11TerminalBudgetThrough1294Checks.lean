import Mathlib.Data.Nat.Basic
import Mathlib.Order.MinMax

namespace OMA.Erdos1052Z11TerminalBudgetThrough1294Checks

set_option exponentiation.threshold 5000 in
/-- Bound the successor of the normalized eleven seed throughout the window. -/
theorem normalized_eleven_successor_bound_through_1294 {e : ℕ}
    (he : e = 1138 ∨ e = 1214 ∨ e = 1294) :
    (1 + 11 ^ e) / 122 + 1 ≤ (2 : ℕ) ^ 4470 := by
  rcases he with rfl | rfl | rfl <;> decide +kernel

/-- Each of the four terminal group budgets forces the same half-index cutoff. -/
theorem binary_half_lt_3622_of_terminal_budget {s : ℕ}
    (h : 2 * s ≤ 954 + max (4470 + 3)
      (max (4470 + 2 + (s / 2 + 6)) (max (s + 2 + 2 + 2248) (2248 + 2 * (s / 2 + 6))))) :
    s < 3622 := by
  rw [Nat.add_comm 954, ← Nat.sub_le_iff_le_add] at h
  simp only [le_max_iff] at h
  rcases h with h | h | h | h <;> omega

#print axioms normalized_eleven_successor_bound_through_1294
#print axioms binary_half_lt_3622_of_terminal_budget

end OMA.Erdos1052Z11TerminalBudgetThrough1294Checks
