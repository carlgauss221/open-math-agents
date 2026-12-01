import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11DistinctDoubleSupplierResidues

private theorem scaled_successor_multiplier_bound {r y u k : ℕ}
    (hrOdd : Odd r) (hr : 2 ^ u ∣ r + 1) (hyPos : 0 < y) (hEq : y + 1 = r * k) :
    (2 : ℕ) ^ u * k ≤ 4 * y := by
  have hrPos : 0 < r := by
    obtain ⟨j, hj⟩ := hrOdd
    omega
  have hSize : (2 : ℕ) ^ u ≤ 2 * r := by
    have hBound := Nat.le_of_dvd (Nat.succ_pos r) hr
    omega
  calc
    _ ≤ (2 * r) * k := Nat.mul_le_mul_right _ hSize
    _ = 2 * (y + 1) := by rw [Nat.mul_assoc, ← hEq]
    _ ≤ _ := by omega

private theorem successor_correction_modEq_zero {M r y k : ℕ}
    (hDiv : M ∣ r + 1) (hEq : y + 1 = r * k) : y + (k + 1) ≡ 0 [MOD M] := by
  calc
    _ = (y + 1) + k := by omega
    _ = (r + 1) * k := by rw [hEq, Nat.add_mul, Nat.one_mul]
    _ ≡ 0 [MOD M] := by
      simpa only [zero_mul] using (Nat.modEq_zero_iff_dvd.mpr hDiv).mul_right k

/-- Two high successor valuations supplied by separate divisors force a residue at most `H`. -/
theorem no_distinct_double_supplier_of_residues {r q y z Y A u v H : ℕ}
    (hu : A ≤ u) (hv : A ≤ v) (hA : 1 ≤ A) (hrOdd : Odd r) (hqOdd : Odd q)
    (hr : 2 ^ u ∣ r + 1) (hq : 2 ^ v ∣ q + 1) (hyPos : 0 < y) (hzPos : 0 < z)
    (hyz : y * z ∣ Y) (hY : 64 * Y ≤ 2 ^ (u + v) * H)
    (hResLo : H < Y % 2 ^ A) (hResHi : Y % 2 ^ A + H < 2 ^ A)
    (hRy : r ∣ y + 1) (hQz : q ∣ z + 1) : False := by
  let M := (2 : ℕ) ^ A
  change H < Y % M at hResLo
  change Y % M + H < M at hResHi
  have hRM : M ∣ r + 1 := (pow_dvd_pow 2 hu).trans hr
  have hQM : M ∣ q + 1 := (pow_dvd_pow 2 hv).trans hq
  obtain ⟨d, hd⟩ := hyz
  obtain ⟨k, hk⟩ := hRy
  obtain ⟨l, hl⟩ := hQz
  have hkPos : 0 < k := Nat.pos_of_ne_zero fun hZero => by simp [hZero] at hk
  have hlPos : 0 < l := Nat.pos_of_ne_zero fun hZero => by simp [hZero] at hl
  have hySize := scaled_successor_multiplier_bound hrOdd hr hyPos hk
  have hzSize := scaled_successor_multiplier_bound hqOdd hq hzPos hl
  have hPowerPos : 0 < (2 : ℕ) ^ (u + v) :=
    (by decide : 0 < (2 : ℕ) ^ 1).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ u + v))
  have hCorrectionBound : (k + 1) * (l + 1) * d ≤ H := by
    apply Nat.le_of_mul_le_mul_left _ hPowerPos
    calc
      (2 : ℕ) ^ (u + v) * ((k + 1) * (l + 1) * d) ≤
          2 ^ (u + v) * ((2 * k) * (2 * l) * d) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
      _ = ((2 : ℕ) ^ u * k) * (2 ^ v * l) * (4 * d) := by rw [pow_add]; ring
      _ ≤ ((4 * y) * (4 * z)) * (4 * d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hySize hzSize)
      _ = 64 * Y := by rw [hd]; ring
      _ ≤ _ := hY
  have hyMod := successor_correction_modEq_zero hRM hk
  have hzMod := successor_correction_modEq_zero hQM hl
  have hProd : y * z ≡ (k + 1) * (l + 1) [MOD M] := by
    apply Nat.ModEq.add_right_cancel' ((k + 1) * z)
    have hLeft : y * z + (k + 1) * z ≡ 0 [MOD M] := by
      simpa only [Nat.add_mul, zero_mul] using hyMod.mul_right z
    have hRight : (k + 1) * (l + 1) + (k + 1) * z ≡ 0 [MOD M] := by
      simpa only [Nat.mul_add, mul_zero, Nat.add_comm ((k + 1) * z)] using hzMod.mul_left (k + 1)
    exact hLeft.trans hRight.symm
  have hResidue := hProd.mul_right d
  rw [← hd] at hResidue
  have hCorrectionLt : (k + 1) * (l + 1) * d < M := by omega
  change Y % M = ((k + 1) * (l + 1) * d) % M at hResidue
  rw [Nat.mod_eq_of_lt hCorrectionLt] at hResidue
  omega

end OMA.Erdos1052Z11DistinctDoubleSupplierResidues
