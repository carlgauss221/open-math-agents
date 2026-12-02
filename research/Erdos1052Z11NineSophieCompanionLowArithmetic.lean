import Erdos1052Z11NineElevenChainValuationCuts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineSophieCompanionLowArithmetic

open OMA.Erdos1052Z11NineElevenChainValuationCuts (not_dvd_add_of_positive_correction_in_gap)

set_option Elab.async false
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 12000

private theorem companion_correction_cut : 40 * (11 : ℕ) ^ 501 * 10 ^ 508 < 10 ^ 1032 := by
  decide +kernel

private theorem companion_binary_gap : 1 + (10 : ℕ) ^ 1032 < 2 ^ 3440 := by
  decide +kernel

private theorem companion_size_cut_wide :
    20 * (11 : ℕ) ^ 1500 * 10 ^ 508 * 2 ^ 3439 < 2 ^ 10321 := by
  decide +kernel

private theorem companion_size_cut_narrow :
    20 * (11 : ℕ) ^ 1500 * 10 ^ 508 * 2 ^ 998 < 2 ^ 9822 := by
  decide +kernel

/-- The two block factors have too little eleven weight to satisfy both residue gaps. -/
theorem sophie_companion_low_arithmetic {u b R c p q j k l D F J t : ℕ}
    (hu : 9823 ≤ u) (hb : b ≤ 2 * u - 19644)
    (hR : R = c * p * q) (hc : c = 1 ∨ c = 5) (hSize : 2 ^ (u - 1) ≤ R)
    (hjk : j + k ≤ 501) (hD : 0 < D) (hF : 0 < F) (hJ : 0 < J)
    (hCap : D * F * J ≤ 10 ^ 508)
    (hP : p + 1 = 2 * 11 ^ j * D * t) (hQ : q + 1 = 2 * 11 ^ k * F)
    (hT : t + 1 = 2 ^ b * 11 ^ l * J)
    (hEleven : R % 11 ^ 1000 + 10 ^ 1032 < 11 ^ 1000) (hBinary : R % 2 ^ 3440 = 1) :
    False := by
  let U : ℕ := 2 * 11 ^ j * D
  let Q : ℕ := 2 * 11 ^ k * F
  let M : ℕ := c * q * (1 + U)
  change p + 1 = U * t at hP
  change q + 1 = Q at hQ
  have hC : 0 < c ∧ c ≤ 5 := by rcases hc with rfl | rfl <;> decide
  have hUPos : 0 < U := Nat.mul_pos (by positivity : 0 < 2 * 11 ^ j) hD
  have hQPos : 0 < q := by
    have hQTwo : 2 ≤ Q :=
      (Nat.le_mul_of_pos_right 2 (by positivity : 0 < (11 : ℕ) ^ k)).trans
        (Nat.le_mul_of_pos_right _ hF)
    omega
  have hQLe : q ≤ Q := by rw [← hQ]; exact Nat.le_succ _
  have hDF : D * F ≤ 10 ^ 508 := (Nat.le_mul_of_pos_right _ hJ).trans hCap
  have hMPos : 0 < M :=
    Nat.mul_pos (Nat.mul_pos hC.1 hQPos) (hUPos.trans_le (Nat.le_add_left _ _))
  have hMSize : M < 10 ^ 1032 := calc
    M ≤ c * Q * (2 * U) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hQLe) (by omega)
    _ = (8 * c) * 11 ^ (j + k) * (D * F) := by
      dsimp only [Q, U]
      rw [pow_add]
      ring
    _ ≤ 40 * 11 ^ 501 * 10 ^ 508 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hC.2)
        (Nat.pow_le_pow_right (by decide) hjk)) hDF
    _ < _ := companion_correction_cut
  have hCorrection : R + M = c * q * U * (t + 1) := calc
    _ = c * q * (p + 1) + c * q * U := by rw [hR]; dsimp only [M]; ring
    _ = _ := by rw [hP]; ring
  have hl : l ≤ 999 := by
    by_contra h
    have hDvdT : (11 : ℕ) ^ l ∣ t + 1 := ⟨2 ^ b * J, by rw [hT]; ac_rfl⟩
    have hDvd : (11 : ℕ) ^ 1000 ∣ R + M := by
      rw [hCorrection]
      exact (pow_dvd_pow 11 (show 1000 ≤ l by omega)).trans (hDvdT.trans (dvd_mul_left _ _))
    exact not_dvd_add_of_positive_correction_in_gap hMPos hMSize hEleven hDvd
  have hbWide : b ≤ 3439 := by
    by_contra h
    have hDvdT : (2 : ℕ) ^ b ∣ t + 1 := ⟨11 ^ l * J, by rw [hT]; ac_rfl⟩
    have hDvd : (2 : ℕ) ^ 3440 ∣ R + M := by
      rw [hCorrection]
      exact (pow_dvd_pow 2 (show 3440 ≤ b by omega)).trans (hDvdT.trans (dvd_mul_left _ _))
    have hGap : R % 2 ^ 3440 + 10 ^ 1032 < 2 ^ 3440 := by
      rw [hBinary]
      exact companion_binary_gap
    exact not_dvd_add_of_positive_correction_in_gap hMPos hMSize hGap hDvd
  let H : ℕ := 20 * 11 ^ 1500 * 10 ^ 508
  have hRSize : R ≤ H * 2 ^ b := calc
    R = c * p * q := hR
    _ ≤ c * (p + 1) * Q :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) hQLe
    _ = c * (U * t) * Q := by rw [hP]
    _ ≤ c * (U * (t + 1)) * Q := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    _ = (4 * c) * 11 ^ (j + k + l) * (D * F * J) * 2 ^ b := by
      rw [hT, pow_add 11 (j + k) l, pow_add 11 j k]
      dsimp only [Q, U]
      ring
    _ ≤ H * 2 ^ b := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hC.2)
        (Nat.pow_le_pow_right (by decide) (show j + k + l ≤ 1500 by omega))) hCap)
  have huSize : (2 : ℕ) ^ (u - 1) < 2 ^ 10321 := calc
    _ ≤ R := hSize
    _ ≤ H * 2 ^ b := hRSize
    _ ≤ H * 2 ^ 3439 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two hbWide)
    _ < _ := companion_size_cut_wide
  have huHi : u ≤ 10321 := by
    have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp huSize
    omega
  have hbNarrow : b ≤ 998 := by omega
  have hTooSmall : R < (2 : ℕ) ^ 9822 := calc
    _ ≤ H * 2 ^ b := hRSize
    _ ≤ H * 2 ^ 998 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two hbNarrow)
    _ < _ := companion_size_cut_narrow
  have hTooLarge : (2 : ℕ) ^ 9822 ≤ R :=
    (Nat.pow_le_pow_right Nat.zero_lt_two (show 9822 ≤ u - 1 by omega)).trans hSize
  exact (not_lt_of_ge hTooLarge) hTooSmall

#print axioms sophie_companion_low_arithmetic

end OMA.Erdos1052Z11NineSophieCompanionLowArithmetic
