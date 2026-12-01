import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11DoubleSupplierResidues

private theorem terminal_multiplier_bound {T k d y Y H : ℕ}
    (hT : 0 < T) (hEq : Y = y * d) (hyPos : 0 < y)
    (hY : 16 * Y ≤ T * H) (hTerminal : T * k ≤ 4 * (y + 1)) :
    2 * (k * d) ≤ H := by
  apply Nat.le_of_mul_le_mul_left _ hT
  calc
    T * (2 * (k * d)) = (T * k) * (2 * d) := by ac_rfl
    _ ≤ (4 * (y + 1)) * (2 * d) := Nat.mul_le_mul_right _ hTerminal
    _ ≤ (8 * y) * (2 * d) := Nat.mul_le_mul_right _ (by omega)
    _ = 16 * Y := by rw [hEq]; ring
    _ ≤ T * H := hY

private theorem product_modEq_one_of_successors {M r q : ℕ}
    (hr : M ∣ r + 1) (hq : M ∣ q + 1) : r * q ≡ 1 [MOD M] := by
  have hrZero := Nat.modEq_zero_iff_dvd.mpr hr
  have hqZero := Nat.modEq_zero_iff_dvd.mpr hq
  calc
    r * q ≡ r * q + ((r + 1) + (q + 1)) [MOD M] := by
      simpa using ((hrZero.add hqZero).add_left (r * q)).symm
    _ = (r + 1) * (q + 1) + 1 := by ring
    _ ≡ 1 [MOD M] := by simpa using (hrZero.mul hqZero).add_right 1

/-- Two high successor valuations at a fork or chain force a residue outside the allowed window. -/
theorem no_double_supplier_of_residues {r q y Y A u v H : ℕ}
    (hu : A ≤ u) (hv : A ≤ v) (hA : 1 ≤ A) (hrOdd : Odd r) (hqOdd : Odd q)
    (hr : 2 ^ u ∣ r + 1) (hq : 2 ^ v ∣ q + 1) (hy : y ∣ Y) (hyPos : 0 < y)
    (hY : 16 * Y ≤ 2 ^ (u + v) * H)
    (hResLo : H < Y % 2 ^ A) (hResHi : Y % 2 ^ A + H < 2 ^ A)
    (hShape : (r * q ∣ y + 1) ∨ (r ∣ q + 1 ∧ q ∣ y + 1)) : False := by
  let M := (2 : ℕ) ^ A
  change H < Y % M at hResLo
  change Y % M + H < M at hResHi
  have hRM : M ∣ r + 1 := (pow_dvd_pow 2 hu).trans hr
  have hQM : M ∣ q + 1 := (pow_dvd_pow 2 hv).trans hq
  have hM : 2 ≤ M := by
    simpa only [M, pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hA
  have hrPos : 0 < r := by
    have hRSize := Nat.le_of_dvd (Nat.succ_pos r) hRM
    omega
  have hqPos : 0 < q := by
    obtain ⟨j, hj⟩ := hqOdd
    omega
  have hRSize : (2 : ℕ) ^ u ≤ 2 * r := by
    have hRSize := Nat.le_of_dvd (Nat.succ_pos r) hr
    omega
  obtain ⟨d, hEq⟩ := hy
  have hPowerPos : 0 < (2 : ℕ) ^ (u + v) := Nat.pow_pos (by decide)
  rcases hShape with hFork | ⟨hrq, hqy⟩
  · obtain ⟨k, hk⟩ := hFork
    have hkPos : 0 < k := Nat.pos_of_ne_zero fun hZero => by simp [hZero] at hk
    have hQSize : (2 : ℕ) ^ v ≤ 2 * q := by
      have hQSize := Nat.le_of_dvd (Nat.succ_pos q) hq
      omega
    have hSize : (2 : ℕ) ^ (u + v) * k ≤ 4 * (y + 1) := calc
      _ = ((2 : ℕ) ^ u * 2 ^ v) * k := by rw [pow_add]
      _ ≤ ((2 * r) * (2 * q)) * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul hRSize hQSize)
      _ = 4 * ((r * q) * k) := by ring
      _ = _ := by rw [hk]
    have hMultiplier := terminal_multiplier_bound hPowerPos hEq hyPos hY hSize
    have hdLe : d ≤ k * d := Nat.le_mul_of_pos_left _ hkPos
    have hMod : Y + d ≡ k * d [MOD M] := calc
      _ = (y + 1) * d := by rw [hEq, Nat.add_mul, Nat.one_mul]
      _ = ((r * q) * k) * d := by rw [hk]
      _ ≡ _ [MOD M] := by
        simpa only [one_mul] using ((product_modEq_one_of_successors hRM hQM).mul_right k).mul_right d
    have hdLt : d < M := by omega
    have hMultLt : k * d < M := by omega
    have hNoCarry : Y % M + d < M := by omega
    change (Y + d) % M = (k * d) % M at hMod
    rw [Nat.add_mod, Nat.mod_eq_of_lt hdLt, Nat.mod_eq_of_lt hNoCarry,
      Nat.mod_eq_of_lt hMultLt] at hMod
    omega
  · obtain ⟨k, hk⟩ := hqy
    have hkPos : 0 < k := Nat.pos_of_ne_zero fun hZero => by simp [hZero] at hk
    have hCo : r.Coprime (2 ^ v) := hrOdd.coprime_two_right.pow_right v
    have hRQ : r * 2 ^ v ∣ q + 1 := hCo.mul_dvd_of_dvd_of_dvd hrq hq
    have hQSize : r * 2 ^ v ≤ 2 * q := by
      have hQSize := Nat.le_of_dvd (Nat.succ_pos q) hRQ
      omega
    have hSize : (2 : ℕ) ^ (u + v) * k ≤ 4 * (y + 1) := calc
      _ = ((2 : ℕ) ^ u * 2 ^ v) * k := by rw [pow_add]
      _ ≤ ((2 * r) * 2 ^ v) * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hRSize)
      _ = 2 * (r * 2 ^ v) * k := by rw [Nat.mul_assoc 2 r]
      _ ≤ (2 * (2 * q)) * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQSize)
      _ = 4 * (q * k) := by ring
      _ = _ := by rw [hk]
    have hMultiplier := terminal_multiplier_bound hPowerPos hEq hyPos hY hSize
    have hCorrection : (k + 1) * d ≤ H := calc
      _ ≤ (2 * k) * d := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (k * d) := Nat.mul_assoc _ _ _
      _ ≤ H := hMultiplier
    have hMain : Y + (k + 1) * d = (q + 1) * (k * d) := calc
      _ = (y + 1) * d + k * d := by rw [hEq]; ring
      _ = (q * k) * d + k * d := by rw [hk]
      _ = _ := by ring
    have hDiv : M ∣ Y + (k + 1) * d := by
      rw [hMain]
      exact hQM.trans (dvd_mul_right _ _)
    have hMod := Nat.dvd_iff_mod_eq_zero.mp hDiv
    have hCorrectionLt : (k + 1) * d < M := by omega
    have hNoCarry : Y % M + (k + 1) * d < M := by omega
    rw [Nat.add_mod, Nat.mod_eq_of_lt hCorrectionLt, Nat.mod_eq_of_lt hNoCarry] at hMod
    omega

end OMA.Erdos1052Z11DoubleSupplierResidues
