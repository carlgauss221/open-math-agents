import Mathlib.Data.Finset.Card

namespace OMA.Erdos1052Z11NearExactTenSeventhSourceWindow

/-- Test for a power of two with exponent 1 through 29 in each of the eight
quotient intervals associated to the source (d). -/
def sixthSourceWindowEmpty (d lo hi : ℕ) : Bool :=
  (List.range 9).all fun j =>
    let u := 11 ^ j * d
    decide (2 ^ 29 ≤ (lo + 1) / u ∨
      Nat.log2 ((lo + 1) / u) = Nat.log2 (min ((hi + 1) / u) (2 ^ 29)))

/-- No permitted source shape lies in a window passing the emptiness test. -/
theorem sixth_source_window_empty_of_shape {d lo hi x a j : ℕ}
    (hd : 0 < d) (hEmpty : sixthSourceWindowEmpty d lo hi = true)
    (ha : 1 ≤ a) (hA : a ≤ 29) (hJ : j ≤ 8) (hEq : x + 1 = 2 ^ a * 11 ^ j * d)
    (hlo : lo < x) : hi < x := by
  by_contra hHi
  let u := 11 ^ j * d
  have hu : 0 < u := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have hEq' : x + 1 = 2 ^ a * u := by simpa only [u, Nat.mul_assoc] using hEq
  have hLow : (lo + 1) / u < 2 ^ a := by
    apply (Nat.div_lt_iff_lt_mul hu).mpr
    rw [← hEq']
    exact Nat.succ_lt_succ hlo
  have hHigh : 2 ^ a ≤ (hi + 1) / u := by
    apply (Nat.le_div_iff_mul_le hu).mpr
    rw [← hEq']
    exact Nat.succ_le_succ (Nat.le_of_not_gt hHi)
  have hExp : 2 ^ a ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) hA
  have hRow : 2 ^ 29 ≤ (lo + 1) / u ∨
      Nat.log2 ((lo + 1) / u) = Nat.log2 (min ((hi + 1) / u) (2 ^ 29)) :=
    of_decide_eq_true (List.all_eq_true.mp hEmpty j (List.mem_range.mpr (by omega)))
  rcases hRow with hBeyond | hLogs
  · exact (not_le_of_gt hLow) (hExp.trans hBeyond)
  have hLogLow : Nat.log2 ((lo + 1) / u) < a := by
    by_cases hZero : (lo + 1) / u = 0
    · rw [hZero, Nat.log2_zero]
      omega
    · exact (Nat.log2_lt hZero).mpr hLow
  have hHighClamped : 2 ^ a ≤ min ((hi + 1) / u) (2 ^ 29) := le_min hHigh hExp
  have hHighPos : 0 < min ((hi + 1) / u) (2 ^ 29) :=
    (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hHighClamped
  have hLogHigh : a ≤ Nat.log2 (min ((hi + 1) / u) (2 ^ 29)) :=
    (Nat.le_log2 (Nat.ne_of_gt hHighPos)).mpr hHighClamped
  rw [hLogs] at hLogLow
  exact (not_le_of_gt hLogLow) hLogHigh

end OMA.Erdos1052Z11NearExactTenSeventhSourceWindow
