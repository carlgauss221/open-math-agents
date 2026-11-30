import Erdos1052Z11NearExactTenSeedCoreTree

namespace OMA.Erdos1052Z11NearExactTenSeedCore.CoreTree

/-- Cover the possible exponents in one row without testing powers outside
the numeric interval. The lower and upper bounds on a value are both strict. -/
def rowOK (tree : CoreTree) (lo hi maxA d j : ℕ) : Bool :=
  let base := 11 ^ j * d
  let first := ((lo + 1) / base).log2
  let last := min maxA (hi / base).log2
  (List.range (last - first)).all fun i =>
    tree.contains (2 ^ (i + first + 1) * base - 1)

theorem row_covered {tree : CoreTree} {lo hi maxA d j a x : ℕ}
    (hLo : lo < x) (hHi : x < hi) (ha : 1 ≤ a) (haHi : a ≤ maxA)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * d)
    (hRow : tree.rowOK lo hi maxA d j = true) :
    x ∈ tree.toList := by
  let base := 11 ^ j * d
  let first := ((lo + 1) / base).log2
  let last := min maxA (hi / base).log2
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hShape)
  have hBase : 0 < base := Nat.mul_pos (Nat.pow_pos (by decide)) hdPos
  have hPower : (2 : ℕ) ^ a * base = x + 1 := by
    simpa only [base, Nat.mul_assoc] using hShape.symm
  have hTooSmall : ¬ (2 : ℕ) ^ a ≤ (lo + 1) / base := by
    intro hBad
    have hMul := (Nat.le_div_iff_mul_le hBase).mp hBad
    rw [hPower] at hMul
    exact (Nat.not_le_of_gt (Nat.succ_lt_succ hLo)) hMul
  have hFirst : first < a := by
    change ((lo + 1) / base).log2 < a
    by_cases hZero : (lo + 1) / base = 0
    · rw [hZero, Nat.log2_zero]
      omega
    · exact (Nat.log2_lt hZero).mpr (Nat.lt_of_not_ge hTooSmall)
  have hBound : (2 : ℕ) ^ a ≤ hi / base := by
    apply (Nat.le_div_iff_mul_le hBase).mpr
    rw [hPower]
    exact Nat.succ_le_of_lt hHi
  have hCapPos : 0 < hi / base := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hBound
  have hLast : a ≤ last := Nat.le_min.mpr ⟨haHi, (Nat.le_log2 (Nat.ne_of_gt hCapPos)).mpr hBound⟩
  change (List.range (last - first)).all
    (fun i => tree.contains (2 ^ (i + first + 1) * base - 1)) = true at hRow
  have hAt := List.all_eq_true.mp hRow (a - first - 1) (List.mem_range.mpr (by omega))
  have hIndex : a - first - 1 + first + 1 = a := by omega
  exact mem_of_contains (by simpa only [hIndex, hPower, Nat.add_sub_cancel] using hAt)

end OMA.Erdos1052Z11NearExactTenSeedCore.CoreTree
