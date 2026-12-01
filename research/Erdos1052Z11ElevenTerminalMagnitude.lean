import Erdos1052Z11ElevenTerminalCorrection

namespace OMA.Erdos1052Z11ElevenTerminalMagnitude

/-- The two exponent budgets make the product of the modulus and forced
eleven correction larger than the normalized seed. -/
theorem joint_terminal_threshold_of_subexponents {e a j : ℕ}
    (hj : 0 < j) (hExponent : 7 * (e - 2 * j) + 20 ≤ 2 * a) :
    244 * ((1 + (11 : ℕ) ^ e) / 122) < (2 ^ a * 11 ^ j - 1) * (11 ^ j - 1) := by
  let k := e - 2 * j
  let Q := (11 : ℕ) ^ j
  let R := (11 : ℕ) ^ k
  have hQ : 2 ≤ Q := (by decide : 2 ≤ (11 : ℕ) ^ 1).trans
    (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hj)
  have hR : 0 < R := Nat.pow_pos (by decide)
  have hSquare : (1024 * R) ^ 2 ≤ ((2 : ℕ) ^ a) ^ 2 := calc
    _ = (2 : ℕ) ^ 20 * (11 ^ 2) ^ k := by
      have hR2 : R ^ 2 = ((11 : ℕ) ^ 2) ^ k := by
        dsimp only [R]
        rw [← pow_mul, ← pow_mul, mul_comm k 2]
      rw [mul_pow, hR2]
      norm_num
    _ ≤ (2 : ℕ) ^ 20 * (2 ^ 7) ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (11 : ℕ) ^ 2 ≤ 2 ^ 7) _)
    _ = (2 : ℕ) ^ (7 * k + 20) := by rw [← pow_mul, ← pow_add, add_comm 20]
    _ ≤ (2 : ℕ) ^ (2 * a) := Nat.pow_le_pow_right (by decide) hExponent
    _ = _ := by rw [mul_comm 2 a, pow_mul]
  have hPower : 1024 * R ≤ (2 : ℕ) ^ a :=
    (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hSquare
  have hModulus := Nat.mul_le_mul_right Q hPower
  rw [Nat.mul_assoc] at hModulus
  have hQR : 0 < R * Q := Nat.mul_pos hR (by omega)
  have hModulusSub : 512 * (R * Q) ≤ 2 ^ a * Q - 1 := by omega
  have hQSub : Q ≤ 2 * (Q - 1) := by omega
  have heWidth : e ≤ k + j + j := by dsimp only [k]; omega
  have hYPower : (11 : ℕ) ^ e ≤ R * Q * Q := by
    simpa only [R, Q, pow_add] using
      (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) heWidth)
  have hY : (1 + (11 : ℕ) ^ e) / 122 ≤ 11 ^ e := by
    have hPos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
    apply Nat.div_le_of_le_mul
    omega
  have hProduct : 256 * (11 : ℕ) ^ e ≤ (2 ^ a * Q - 1) * (Q - 1) := by
    have hTwice : 2 * (256 * (11 : ℕ) ^ e) ≤ 2 * ((2 ^ a * Q - 1) * (Q - 1)) := calc
      _ = 512 * (11 : ℕ) ^ e := by ring
      _ ≤ 512 * (R * Q * Q) := Nat.mul_le_mul_left _ hYPower
      _ = (512 * (R * Q)) * Q := by ring
      _ ≤ (2 ^ a * Q - 1) * (2 * (Q - 1)) := Nat.mul_le_mul hModulusSub hQSub
      _ = _ := by ring
    omega
  have hPos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
  exact lt_of_lt_of_le (show 244 * ((1 + (11 : ℕ) ^ e) / 122) < 256 * (11 : ℕ) ^ e by omega)
    hProduct

/-- The middle eleven window and the binary weight bound imply the
combination of exponents needed for the terminal correction. -/
theorem joint_exponent_bounds_in_middle_window {e m w : ℕ}
    (he : 5154 ≤ e) (hmLo : 5314 ≤ m) (hmHi : m ≤ 1392 + 7 * e / 4)
    (hw : w ≤ 24 * (m + 5) / 83) :
    let j := e - (778 + w)
    0 < j ∧ 7 * (e - 2 * j) + 20 ≤ 2 * (m - 1408) := by
  dsimp only
  omega

set_option exponentiation.threshold 5000 in
/-- With the binary product estimate, the correction bounds the actual
eleven successor weight independently of the size of the eleven seed. -/
theorem terminal_eleven_weight_le_1187 {e m j w r y Y : ℕ}
    (hm : 1408 ≤ m) (hr : 0 < r) (heBudget : e ≤ 778 + w + j) (hj : j ≤ e)
    (hBinary : (11 : ℕ) ^ w ≤ 2 ^ (m + 5))
    (hTwo : (2 : ℕ) ^ (m - 1408) ∣ r + 1) (hEleven : (11 : ℕ) ^ j ∣ r + 1)
    (hSeed : 122 * Y = 1 + (11 : ℕ) ^ e) (hyY : y ∣ Y)
    (hry : r < y) (hSupplier : r ∣ y + 1) : j ≤ 1187 := by
  let M : ℕ := 2 ^ (m - 1408) * 11 ^ j
  let C : ℕ := 11 ^ 778 * 2 ^ 1413
  have hCoprime : (2 : ℕ).Coprime 11 := by decide
  have hDvd : M ∣ r + 1 := (hCoprime.pow _ _).mul_dvd_of_dvd_of_dvd hTwo hEleven
  have hMEq : 1413 + (m - 1408) = m + 5 := by omega
  have hSeedPower : (11 : ℕ) ^ e ≤ 2 * C * r := calc
    _ ≤ (11 : ℕ) ^ (778 + w + j) := Nat.pow_le_pow_right (by decide) heBudget
    _ = (11 : ℕ) ^ 778 * 11 ^ w * 11 ^ j := by rw [pow_add, pow_add]
    _ ≤ (11 : ℕ) ^ 778 * 2 ^ (m + 5) * 11 ^ j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBinary)
    _ = C * M := by
      dsimp only [C, M]
      rw [← hMEq, pow_add]
      ring
    _ ≤ C * (r + 1) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos r) hDvd)
    _ ≤ C * (2 * r) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hSeedPos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
  have hCorr := OMA.Erdos1052Z11ElevenTerminalCorrection.terminal_eleven_correction_bound
    hEleven hj hSeed hyY hry hSupplier
  have hBound : r * ((11 : ℕ) ^ j - 1) ≤ r * (8 * C) := calc
    _ ≤ 244 * Y := hCorr
    _ = 2 * (122 * Y) := by ring
    _ = 2 * (1 + (11 : ℕ) ^ e) := by rw [hSeed]
    _ ≤ 4 * (11 : ℕ) ^ e := by omega
    _ ≤ 4 * (2 * C * r) := Nat.mul_le_mul_left _ hSeedPower
    _ = _ := by ring
  have hLimited := Nat.le_of_mul_le_mul_left hBound hr
  by_contra! hHigh
  have hTooLarge : (11 : ℕ) ^ 1188 - 1 ≤ 11 ^ j - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega : 1188 ≤ j)) _
  exact (by decide +kernel : (8 : ℕ) * (11 ^ 778 * 2 ^ 1413) < 11 ^ 1188 - 1).not_ge
    (hTooLarge.trans hLimited)

#print axioms joint_terminal_threshold_of_subexponents
#print axioms joint_exponent_bounds_in_middle_window
#print axioms terminal_eleven_weight_le_1187

end OMA.Erdos1052Z11ElevenTerminalMagnitude
