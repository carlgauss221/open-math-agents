import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11LowElevenSuccessorWeight

set_option exponentiation.threshold 2000

/-- A factor of the low eleven seed cannot supply a divisor whose successor
has binary valuation at least 737. -/
theorem low_eleven_successor_weight_impossible {e y r a : ℕ}
    (he : e = 382 ∨ e = 386) (hy : 1 ≤ y) (hSeed : a * y = 1 + 11 ^ e)
    (hDiv : r ∣ y + 1) (hPow : (2 : ℕ) ^ 737 ∣ r + 1) : False := by
  let A : ℕ := 1 + 11 ^ e
  change a * y = A at hSeed
  obtain ⟨c, hY⟩ := hDiv
  let D := a + a * c
  have hc : 1 ≤ c := by
    by_cases hcZero : c = 0
    · rw [hcZero, Nat.mul_zero] at hY
      omega
    · omega
  have ha : a ≤ A := by
    rw [← hSeed]
    exact Nat.le_mul_of_pos_right a hy
  have hProduct : (a * c) * r = A + a := calc
    _ = a * (r * c) := by ac_rfl
    _ = a * (y + 1) := congrArg (a * ·) hY.symm
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hSeed]
  have hAR : a * r ≤ A + a := calc
    _ ≤ (a * c) * r := Nat.mul_le_mul_right r (Nat.le_mul_of_pos_right a hc)
    _ = _ := hProduct
  have hDR : D * r ≤ 4 * A := calc
    _ = a * r + (a * c) * r := Nat.add_mul _ _ _
    _ ≤ (A + a) + (A + a) :=
      Nat.add_le_add hAR (by rw [hProduct])
    _ ≤ 4 * A := by omega
  have hr : (2 : ℕ) ^ 736 ≤ r := by
    have hSize := Nat.le_of_dvd (Nat.succ_pos r) hPow
    have hSplit : (2 : ℕ) ^ 737 = 2 ^ 736 + 2 ^ 736 := by decide +kernel
    have hPos : (0 : ℕ) < 2 ^ 736 := Nat.pow_pos (by decide)
    rw [hSplit] at hSize
    omega
  have hScale : 4 * A ≤ (2 : ℕ) ^ 604 * 2 ^ 736 := by
    rcases he with rfl | rfl <;> decide +kernel
  have hD : D ≤ (2 : ℕ) ^ 604 :=
    Nat.le_of_mul_le_mul_right
      (Nat.le_trans (Nat.mul_le_mul_left D hr) (Nat.le_trans hDR hScale))
      (Nat.pow_pos (by decide))
  have hID : A + D = (a * c) * (r + 1) := by
    rw [Nat.mul_add, Nat.mul_one, hProduct]
    dsimp only [D]
    omega
  have hDVD : (2 : ℕ) ^ 737 ∣ A + D := by
    rw [hID]
    exact Nat.dvd_mul_left_of_dvd hPow _
  have hRemPos : 0 < A % 2 ^ 737 := by
    rcases he with rfl | rfl <;> decide +kernel
  have hGap : A % 2 ^ 737 + 2 ^ 604 < 2 ^ 737 := by
    rcases he with rfl | rfl <;> decide +kernel
  have hDLt : D < (2 : ℕ) ^ 737 := Nat.lt_of_le_of_lt hD (by decide +kernel)
  have hLt : A % 2 ^ 737 + D < 2 ^ 737 := Nat.lt_of_le_of_lt (Nat.add_le_add_left hD _) hGap
  have hRem : (A + D) % 2 ^ 737 = A % 2 ^ 737 + D := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hDLt, Nat.mod_eq_of_lt hLt]
  have hZero := hRem.symm.trans (Nat.mod_eq_zero_of_dvd hDVD)
  exact (Nat.ne_of_gt (Nat.lt_of_lt_of_le hRemPos (Nat.le_add_right _ _))) hZero

#print axioms low_eleven_successor_weight_impossible

end OMA.Erdos1052Z11LowElevenSuccessorWeight
