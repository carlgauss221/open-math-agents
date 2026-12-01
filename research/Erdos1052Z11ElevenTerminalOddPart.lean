import Mathlib

namespace OMA.Erdos1052Z11ElevenTerminalOddPart

private theorem complement_le_of_dvd_add {Y c M : ℕ}
    (hY : 0 < Y % M) (hDvd : M ∣ Y + c) : M - Y % M ≤ c := by
  by_contra! hSmall
  have hc : c < M := by omega
  have hSum : Y % M + c < M := by omega
  have hRem : (Y + c) % M = Y % M + c := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hSum]
  have hZero := Nat.mod_eq_zero_of_dvd hDvd
  omega

/-- The successor relation to a seed divisor bounds the odd part of a
large prime's successor using the remainder of the normalized seed. -/
theorem terminal_odd_part_le {M r y Y d k q : ℕ}
    (hM : 0 < M) (hr : 2 ≤ r) (hk : 2 ≤ k) (hy : y + 1 = k * r)
    (hY : Y = y * d) (hq : r + 1 = M * q) (hResidue : 0 < Y % M) :
    q ≤ (2 * Y / (M - Y % M) + 1) / M := by
  let c := d * (k + 1)
  have hDvd : M ∣ Y + c := by
    refine ⟨d * k * q, ?_⟩
    calc
      Y + c = d * (y + 1) + d * k := by dsimp only [c]; rw [hY]; ring
      _ = d * (k * r) + d * k := by rw [hy]
      _ = d * k * (r + 1) := by ring
      _ = M * (d * k * q) := by rw [hq]; ring
  have hCorrection := complement_le_of_dvd_add hResidue hDvd
  have hCap : r * c ≤ 2 * Y := by
    have hOrder : r + 1 ≤ y := by
      have hMul := Nat.mul_le_mul_right r hk
      omega
    calc
      r * c = d * (k * r) + d * r := by dsimp only [c]; ring
      _ = Y + d * (r + 1) := by rw [← hy, hY]; ring
      _ ≤ Y + d * y := Nat.add_le_add_left (Nat.mul_le_mul_left d hOrder) _
      _ = 2 * Y := by rw [hY]; ring
  have hPositive : 0 < M - Y % M := by
    have hLt := Nat.mod_lt Y hM
    omega
  have hrBound : r ≤ 2 * Y / (M - Y % M) :=
    (Nat.le_div_iff_mul_le hPositive).2 ((Nat.mul_le_mul_left r hCorrection).trans hCap)
  apply (Nat.le_div_iff_mul_le hM).2
  rw [Nat.mul_comm q M, ← hq]
  omega

/-- Adding a complement to a nonzero residue determines that complement modulo the divisor. -/
theorem complement_mod_eq_of_dvd_add {r Y d : ℕ}
    (hRPos : 0 < r) (hResidue : 0 < Y % r) (hDvd : r ∣ Y + d) :
    d % r = r - Y % r := by
  have hd : d % r < r := Nat.mod_lt _ hRPos
  have hYRem := Nat.mod_lt Y hRPos
  have hZero : (Y % r + d % r) % r = 0 := by
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hDvd
  have hAddDvd : r ∣ Y + d % r := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [Nat.add_mod, Nat.mod_mod]
    exact hZero
  have hLow := complement_le_of_dvd_add hResidue hAddDvd
  have hSumLe : r ≤ Y % r + d % r := by omega
  have hSubLt : Y % r + d % r - r < r := by omega
  rw [Nat.mod_eq_sub_mod hSumLe, Nat.mod_eq_of_lt hSubLt] at hZero
  omega

/-- If a larger divisor supplies r and r squared exceeds the seed, the
complementary divisor is uniquely determined by a single remainder. -/
theorem complement_eq_of_large_supplier {r y Y d : ℕ}
    (hRPos : 0 < r) (hResidue : 0 < Y % r) (hSquare : Y < r * r)
    (hy : r < y) (hDvd : r ∣ y + 1) (hY : Y = y * d) : d = r - Y % r := by
  have hd : d < r := by
    by_contra! hLarge
    exact hSquare.not_ge (hY.symm ▸ Nat.mul_le_mul hy.le hLarge)
  have hAddDvd : r ∣ Y + d := by
    simpa only [Nat.add_mul, one_mul, ← hY] using hDvd.mul_right d
  simpa only [Nat.mod_eq_of_lt hd] using
    complement_mod_eq_of_dvd_add hRPos hResidue hAddDvd

#print axioms terminal_odd_part_le
#print axioms complement_mod_eq_of_dvd_add
#print axioms complement_eq_of_large_supplier

end OMA.Erdos1052Z11ElevenTerminalOddPart
