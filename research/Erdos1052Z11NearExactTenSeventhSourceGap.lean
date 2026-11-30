import Mathlib.Data.Finset.Card

namespace OMA.Erdos1052Z11NearExactTenSeventhSourceGap

/-- Test for a power of two with exponent 1 through 31 in each of the nine
quotient intervals associated to the source (d). -/
def seventhSeedSourceEmpty (d lo hi : ℕ) : Bool :=
  (List.range 9).all fun j =>
    let u := 11 ^ j * d
    if hi + 1 < 2 * u then true else
      decide (2 ^ 31 ≤ (lo + 1) / u ∨
      Nat.log2 ((lo + 1) / u) = Nat.log2 (min ((hi + 1) / u) (2 ^ 31)))

/-- No permitted source shape lies in a window passing the emptiness test. -/
theorem seventh_seed_source_window_excludes {d lo hi x a j : ℕ}
    (hd : 0 < d) (hEmpty : seventhSeedSourceEmpty d lo hi = true)
    (ha : 1 ≤ a) (hA : a ≤ 31) (hJ : j ≤ 8) (hEq : x + 1 = 2 ^ a * 11 ^ j * d)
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
  have hExp : 2 ^ a ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hA
  have hMinPower : 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hNoSkip : ¬ hi + 1 < 2 * u := by
    have hFirst : 2 * u ≤ x + 1 := hEq' ▸ Nat.mul_le_mul_right u hMinPower
    exact not_lt_of_ge (hFirst.trans (Nat.succ_le_succ (Nat.le_of_not_gt hHi)))
  have hJoin := List.all_eq_true.mp hEmpty j (List.mem_range.mpr (by omega))
  change (if hi + 1 < 2*u then true else decide (2 ^ 31 ≤ (lo + 1) / u ∨
    Nat.log2 ((lo + 1) / u) = Nat.log2 (min ((hi + 1) / u) (2 ^ 31)))) = true at hJoin
  rw [if_neg hNoSkip] at hJoin
  have hRow : 2 ^ 31 ≤ (lo + 1) / u ∨
      Nat.log2 ((lo + 1) / u) = Nat.log2 (min ((hi + 1) / u) (2 ^ 31)) :=
    of_decide_eq_true hJoin
  rcases hRow with hBeyond | hLogs
  · exact (not_le_of_gt hLow) (hExp.trans hBeyond)
  have hLogLow : Nat.log2 ((lo + 1) / u) < a := by
    by_cases hZero : (lo + 1) / u = 0
    · rw [hZero, Nat.log2_zero]
      omega
    · exact (Nat.log2_lt hZero).mpr hLow
  have hHighClamped : 2 ^ a ≤ min ((hi + 1) / u) (2 ^ 31) := le_min hHigh hExp
  have hHighPos : 0 < min ((hi + 1) / u) (2 ^ 31) :=
    (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hHighClamped
  have hLogHigh : a ≤ Nat.log2 (min ((hi + 1) / u) (2 ^ 31)) :=
    (Nat.le_log2 (Nat.ne_of_gt hHighPos)).mpr hHighClamped
  rw [hLogs] at hLogLow
  exact (not_le_of_gt hLogLow) hLogHigh


/-- The mixed case has a single possible successor for each earlier prime. -/
def seventhSeedMixedEmpty (d lo hi : ℕ) : Bool :=
  let x := 2 * d * 907039141 - 1
  decide (x ≤ lo ∨ hi < x)

theorem seventh_seed_mixed_window_excludes {d lo hi x : ℕ}
    (hEmpty : seventhSeedMixedEmpty d lo hi = true)
    (hEq : x + 1 = 2 * d * 907039141) (hlo : lo < x) : hi < x := by
  have hRows : (2 * d * 907039141 - 1 ≤ lo ∨ hi < 2 * d * 907039141 - 1) :=
    of_decide_eq_true hEmpty
  rw [← hEq, Nat.add_sub_cancel] at hRows
  exact hRows.resolve_left (not_le_of_gt hlo)

end OMA.Erdos1052Z11NearExactTenSeventhSourceGap

