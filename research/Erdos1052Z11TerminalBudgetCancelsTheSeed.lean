import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11TerminalBudgetCancelsTheSeed

/-- A linked successor and the other seed factor bound a power carried by either
source. Combining it with the odd part of the terminal successor cancels the
full seed exponent from the inequality. -/
theorem binary_terminal_weight_le_of_seed_budget {e w q v a budget r y z s : ℕ}
    (hr : 0 < r) (hz : 0 < z) (hs : 0 < s)
    (hOrder : r + 1 ≤ y) (hLink : r ∣ y + 1) (hCoprime : Nat.Coprime 11 r)
    (hR : r + 1 = 2 ^ w * q) (hv : 11 ^ v ∣ q)
    (hSeed : 122 * (y * z * s) = 1 + 11 ^ e)
    (hSource : 11 ^ a ∣ y + 1 ∨ 11 ^ a ∣ z + 1) (hBudget : e ≤ budget + (a + v)) :
    2 ^ w ≤ 11 ^ budget := by
  have hy : 0 < y := by omega
  have hq : 0 < q := by
    by_contra! hZero
    simp [show q = 0 by omega] at hR
  have hProduct : (r + 1) * 11 ^ a ≤ 4 * (y * z * s) := by
    rcases hSource with hyDvd | hzDvd
    · have hBoth : 11 ^ a * r ∣ y + 1 :=
        (hCoprime.pow_left a).mul_dvd_of_dvd_of_dvd hyDvd hLink
      have hBound := Nat.le_of_dvd (Nat.succ_pos y) hBoth
      have hyLe : y ≤ y * z * s := by
        calc
          y = y * 1 * 1 := by simp
          _ ≤ y * z * s := Nat.mul_le_mul (Nat.mul_le_mul_left y (by omega)) (by omega)
      calc
        (r + 1) * 11 ^ a ≤ (2 * r) * 11 ^ a := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (11 ^ a * r) := by ac_rfl
        _ ≤ 2 * (y + 1) := Nat.mul_le_mul_left 2 hBound
        _ ≤ 4 * y := by omega
        _ ≤ 4 * (y * z * s) := Nat.mul_le_mul_left 4 hyLe
    · have hBound := Nat.le_of_dvd (Nat.succ_pos z) hzDvd
      have hyzLe : y * z ≤ y * z * s := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (y * z) (show 1 ≤ s by omega)
      calc
        (r + 1) * 11 ^ a ≤ y * (z + 1) := Nat.mul_le_mul hOrder hBound
        _ ≤ y * (2 * z) := Nat.mul_le_mul_left y (by omega)
        _ = 2 * (y * z) := by ac_rfl
        _ ≤ 4 * (y * z * s) := by omega
  have hPow : 2 ^ w * 11 ^ (a + v) ≤ 11 ^ e := by
    have hElevenPos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
    calc
      2 ^ w * 11 ^ (a + v) = (2 ^ w * 11 ^ a) * 11 ^ v := by rw [pow_add, Nat.mul_assoc]
      _ ≤ (2 ^ w * 11 ^ a) * q := Nat.mul_le_mul_left _ (Nat.le_of_dvd hq hv)
      _ = (r + 1) * 11 ^ a := by rw [hR]; ac_rfl
      _ ≤ 4 * (y * z * s) := hProduct
      _ ≤ 11 ^ e := by omega
  have hScaled := Nat.mul_le_mul_right (11 ^ budget) hPow
  have hPowerOrder : 11 ^ e ≤ (11 : ℕ) ^ (a + v) * 11 ^ budget := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide) : 0 < (11 : ℕ) ^ e)
  calc
    2 ^ w * 11 ^ e ≤ 2 ^ w * (11 ^ (a + v) * 11 ^ budget) := Nat.mul_le_mul_left _ hPowerOrder
    _ = (2 ^ w * 11 ^ (a + v)) * 11 ^ budget := by rw [Nat.mul_assoc]
    _ ≤ 11 ^ e * 11 ^ budget := hScaled
    _ = 11 ^ budget * 11 ^ e := Nat.mul_comm _ _

#print axioms binary_terminal_weight_le_of_seed_budget

end OMA.Erdos1052Z11TerminalBudgetCancelsTheSeed
