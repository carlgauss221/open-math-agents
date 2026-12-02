import Erdos1052Z11NineElevenChainValuationCuts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineSophieSingletonArithmetic

open OMA.Erdos1052Z11NineElevenChainValuationCuts (not_dvd_add_of_positive_correction_in_gap)

set_option Elab.async false
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 12000

private theorem singleton_correction_cut :
    5 * (1 + 2 * 11 ^ 3 * (10 : ℕ) ^ 508) < 10 ^ 513 := by
  decide +kernel

private theorem singleton_size_cut :
    5 * (2 * (11 : ℕ) ^ 501 * 10 ^ 508 * 2 ^ 1999) < 2 ^ 9822 := by
  decide +kernel

private theorem singleton_binary_gap : 1 + (10 : ℕ) ^ 513 < 2 ^ 2000 := by
  decide +kernel

/-- A singleton Sophie block with a supplied prime cannot satisfy both residue gaps. -/
theorem sophie_singleton_arithmetic {R c p t b j k D F : ℕ}
    (hR : R = c * p) (hc : c = 1 ∨ c = 5) (hSize : 2 ^ 9822 ≤ 5 * p)
    (hj : j ≤ 3) (hDF : D * F ≤ 10 ^ 508) (hD : 0 < D) (hF : 0 < F)
    (hP : p + 1 = 2 * 11 ^ j * D * t) (hT : t + 1 = 2 ^ b * 11 ^ k * F)
    (hEleven : R % 11 ^ 499 + 10 ^ 513 < 11 ^ 499) (hBinary : R % 2 ^ 2000 = 1) :
    False := by
  let U : ℕ := 2 * 11 ^ j * D
  let K : ℕ := c * (1 + U)
  change p + 1 = U * t at hP
  have hC : 0 < c ∧ c ≤ 5 := by rcases hc with rfl | rfl <;> decide
  have hUPos : 0 < U := Nat.mul_pos (by positivity : 0 < 2 * 11 ^ j) hD
  have hKPos : 0 < K := Nat.mul_pos hC.1 (hUPos.trans_le (Nat.le_add_left _ _))
  have hDLe : D ≤ 10 ^ 508 := (Nat.le_mul_of_pos_right _ hF).trans hDF
  have hKSize : K < 10 ^ 513 := calc
    K ≤ 5 * (1 + 2 * 11 ^ 3 * 10 ^ 508) := Nat.mul_le_mul hC.2 (Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hj)) hDLe) 1)
    _ < _ := singleton_correction_cut
  have hCorrection : R + K = c * U * (t + 1) := calc
    _ = c * (p + 1) + c * U := by rw [hR]; dsimp only [K]; ring
    _ = _ := by rw [hP]; ring
  have hk : k ≤ 498 := by
    by_contra h
    have hDvdT : (11 : ℕ) ^ k ∣ t + 1 :=
      ⟨2 ^ b * F, by rw [hT]; ac_rfl⟩
    have hDvd : (11 : ℕ) ^ 499 ∣ R + K := by
      rw [hCorrection]
      exact (pow_dvd_pow 11 (show 499 ≤ k by omega)).trans (hDvdT.trans (dvd_mul_left _ _))
    exact not_dvd_add_of_positive_correction_in_gap hKPos hKSize hEleven hDvd
  have hPSize : p + 1 ≤ 2 * 11 ^ 501 * 10 ^ 508 * 2 ^ b := calc
    _ = U * t := hP
    _ ≤ U * (t + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = 2 * 11 ^ (j + k) * (D * F) * 2 ^ b := by
      rw [hT, pow_add]
      dsimp only [U]
      ac_rfl
    _ ≤ 2 * 11 ^ 501 * 10 ^ 508 * 2 ^ b := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) hDF)
  have hb : 2000 ≤ b := by
    by_contra h
    have hSmall : 5 * p < 2 ^ 9822 := calc
      _ ≤ 5 * (p + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ ≤ 5 * (2 * 11 ^ 501 * 10 ^ 508 * 2 ^ b) := Nat.mul_le_mul_left _ hPSize
      _ ≤ 5 * (2 * 11 ^ 501 * 10 ^ 508 * 2 ^ 1999) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
      _ < _ := singleton_size_cut
    exact (not_lt_of_ge hSize) hSmall
  have hDvdT : (2 : ℕ) ^ b ∣ t + 1 := ⟨11 ^ k * F, by rw [hT]; ac_rfl⟩
  have hDvd : (2 : ℕ) ^ 2000 ∣ R + K := by
    rw [hCorrection]
    exact (pow_dvd_pow 2 hb).trans (hDvdT.trans (dvd_mul_left _ _))
  have hGap : R % 2 ^ 2000 + 10 ^ 513 < 2 ^ 2000 := by
    rw [hBinary]
    exact singleton_binary_gap
  exact not_dvd_add_of_positive_correction_in_gap hKPos hKSize hGap hDvd

#print axioms sophie_singleton_arithmetic

end OMA.Erdos1052Z11NineSophieSingletonArithmetic
