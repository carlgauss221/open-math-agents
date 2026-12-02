import Erdos1052Z11NineSophieSingletonArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieSingletonHalfIndexCap

open OMA.Erdos1052Z11NineElevenChainValuationCuts (not_dvd_add_of_positive_correction_in_gap)
open private singleton_correction_cut from Erdos1052Z11NineSophieSingletonArithmetic

set_option Elab.async false
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 6500

private theorem singleton_binary_gap_1711 : 1 + (10 : ℕ) ^ 513 < 2 ^ 1711 := by
  decide +kernel

private theorem singleton_size_cut_5135 :
    5 * (2 * (11 : ℕ) ^ 501 * 10 ^ 508 * 2 ^ 1710) < 2 ^ 5135 := by
  decide +kernel

/-- A supplied singleton Sophie block restricts the binary seed half-index. -/
theorem sophie_singleton_half_index_le_5135 {u R c p t b j k D F : ℕ}
    (hu : 4157 ≤ u) (hR : R = c * p) (hc : c = 1 ∨ c = 5) (hSize : 2 ^ (u - 1) ≤ 5 * p)
    (hj : j ≤ 3) (hD : 0 < D) (hF : 0 < F) (hCap : D * F ≤ 10 ^ 508)
    (hP : p + 1 = 2 * 11 ^ j * D * t) (hT : t + 1 = 2 ^ b * 11 ^ k * F)
    (hEleven : R % 11 ^ 499 + 10 ^ 513 < 11 ^ 499) (hBinary : R % 2 ^ 1711 = 1) :
    u ≤ 5135 := by
  let U : ℕ := 2 * 11 ^ j * D
  let K : ℕ := c * (1 + U)
  change p + 1 = U * t at hP
  have hC : 0 < c ∧ c ≤ 5 := by rcases hc with rfl | rfl <;> decide
  have hUPos : 0 < U := Nat.mul_pos (by positivity : 0 < 2 * 11 ^ j) hD
  have hKPos : 0 < K := Nat.mul_pos hC.1 (hUPos.trans_le (Nat.le_add_left _ _))
  have hDLe : D ≤ 10 ^ 508 := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hKSize : K < 10 ^ 513 := calc
    K ≤ 5 * (1 + 2 * 11 ^ 3 * 10 ^ 508) := Nat.mul_le_mul hC.2 (Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hj)) hDLe) 1)
    _ < _ := singleton_correction_cut
  have hCorrection : R + K = c * U * (t + 1) := calc
    _ = c * (p + 1) + c * U := by rw [hR]; dsimp only [K]; ring
    _ = _ := by rw [hP]; ring
  have hTerminalDvd {d : ℕ} (h : d ∣ t + 1) : d ∣ R + K := by
    rw [hCorrection]
    exact h.trans (dvd_mul_left _ _)
  have hk : k ≤ 498 := by
    by_contra h
    have hd : (11 : ℕ) ^ k ∣ t + 1 := ⟨2 ^ b * F, by rw [hT]; ac_rfl⟩
    exact not_dvd_add_of_positive_correction_in_gap hKPos hKSize hEleven
      (hTerminalDvd ((pow_dvd_pow 11 (show 499 ≤ k by omega)).trans hd))
  have hb : b ≤ 1710 := by
    by_contra h
    have hd : (2 : ℕ) ^ b ∣ t + 1 := ⟨11 ^ k * F, by rw [hT]; ac_rfl⟩
    have hGap : R % 2 ^ 1711 + 10 ^ 513 < 2 ^ 1711 := by
      rw [hBinary]
      exact singleton_binary_gap_1711
    exact not_dvd_add_of_positive_correction_in_gap hKPos hKSize hGap
      (hTerminalDvd ((pow_dvd_pow 2 (show 1711 ≤ b by omega)).trans hd))
  have hPSize : p + 1 ≤ 2 * 11 ^ 501 * 10 ^ 508 * 2 ^ 1710 := calc
    _ = U * t := hP
    _ ≤ U * (t + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = 2 * 11 ^ (j + k) * (D * F) * 2 ^ b := by
      rw [hT, pow_add]
      dsimp only [U]
      ac_rfl
    _ ≤ 2 * 11 ^ 501 * 10 ^ 508 * 2 ^ 1710 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) hCap)
      (Nat.pow_le_pow_right Nat.zero_lt_two hb)
  have hPower : (2 : ℕ) ^ (u - 1) < 2 ^ 5135 := calc
    _ ≤ 5 * p := hSize
    _ ≤ 5 * (p + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ ≤ 5 * (2 * 11 ^ 501 * 10 ^ 508 * 2 ^ 1710) := Nat.mul_le_mul_left _ hPSize
    _ < _ := singleton_size_cut_5135
  have hPred : u - 1 < 5135 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hPower
  calc
    u = u - 1 + 1 := (Nat.sub_add_cancel (show 1 ≤ u by omega)).symm
    _ ≤ 5135 := Nat.succ_le_of_lt hPred

#print axioms sophie_singleton_half_index_le_5135

end OMA.Erdos1052Z11NineSophieSingletonHalfIndexCap
