import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineSuppliedPairActualCorrection

set_option Elab.async false
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

/-- A supplied factor in a Sophie pair furnishes a small positive correction
that is divisible by the companion's eleven weight after addition. -/
theorem supplied_sophie_pair_actual_correction
    {H p q c R D F J j k l t b : ℕ}
    (hSquare : H ^ 2 ≤ 20 * (p * q))
    (hc : c = 1 ∨ c = 5) (hR : R = c * p * q)
    (hHPos : 0 < H) (hD : 0 < D) (hF : 0 < F) (hJ : 0 < J)
    (hjl : j + l ≤ 501)
    (hP : p + 1 = 2 * 11 ^ j * D * t) (hQ : q + 1 = 2 * 11 ^ k * F)
    (hT : t + 1 = 2 ^ b * 11 ^ l * J)
    (hScale : 320 * (2 ^ b * 11 ^ 501 * (D * F * J)) < H) :
    4 * H < (11 : ℕ) ^ k ∧ c * p < H ∧ (11 : ℕ) ^ k ∣ R + c * p := by
  let U : ℕ := 2 * 11 ^ j * D
  let V : ℕ := 2 ^ b * 11 ^ l * J
  let K : ℕ := 2 ^ b * 11 ^ 501 * (D * F * J)
  change 320 * K < H at hScale
  change p + 1 = U * t at hP
  change t + 1 = V at hT
  have hC : c ≤ 5 := by rcases hc with rfl | rfl <;> decide
  have hKPos : 0 < K :=
    Nat.mul_pos (by positivity : 0 < (2 : ℕ) ^ b * 11 ^ 501) (Nat.mul_pos (Nat.mul_pos hD hF) hJ)
  have hPBound : p ≤ U * V := calc
    p ≤ p + 1 := Nat.le_succ _
    _ = U * t := hP
    _ ≤ U * (t + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = U * V := by rw [hT]
  have hPow : (11 : ℕ) ^ (j + l) ≤ 11 ^ 501 := Nat.pow_le_pow_right (by decide) hjl
  have hPairBound : p * q ≤ 4 * K * 11 ^ k := calc
    p * q ≤ (U * V) * (q + 1) := Nat.mul_le_mul hPBound (Nat.le_succ _)
    _ = 4 * (2 ^ b * 11 ^ (j + l) * (D * F * J)) * 11 ^ k := by
      rw [hQ, pow_add 11 j l]
      dsimp only [U, V]
      ring
    _ ≤ 4 * K * 11 ^ k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPow)))
  have hWeight : 4 * H < (11 : ℕ) ^ k := by
    apply (mul_lt_mul_iff_right₀ hHPos).mp
    calc
      H * (4 * H) = 4 * H ^ 2 := by ring
      _ ≤ 4 * (20 * (p * q)) := Nat.mul_le_mul_left _ hSquare
      _ ≤ 4 * (20 * (4 * K * 11 ^ k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPairBound)
      _ = (320 * K) * 11 ^ k := by ring
      _ < H * 11 ^ k := Nat.mul_lt_mul_of_pos_right hScale (by positivity)
  have hDJ : D * J ≤ D * F * J := calc
    _ ≤ (D * J) * F := Nat.le_mul_of_pos_right _ hF
    _ = D * F * J := by ac_rfl
  have hCorrection : c * p < H := calc
    _ ≤ c * (U * V) := Nat.mul_le_mul_left _ hPBound
    _ = (2 * c) * (2 ^ b * 11 ^ (j + l) * (D * J)) := by
      rw [pow_add 11 j l]
      dsimp only [U, V]
      ring
    _ ≤ 10 * K := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hC)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hPow) hDJ)
    _ < 320 * K := Nat.mul_lt_mul_of_pos_right (by decide) hKPos
    _ < H := hScale
  have hDivQ : (11 : ℕ) ^ k ∣ q + 1 := ⟨2 * F, by rw [hQ]; ac_rfl⟩
  have hDvd : (11 : ℕ) ^ k ∣ R + c * p := by
    rw [show R + c * p = (c * p) * (q + 1) by rw [hR]; ring]
    exact hDivQ.trans (dvd_mul_left _ _)
  exact ⟨hWeight, hCorrection, hDvd⟩

#print axioms supplied_sophie_pair_actual_correction

end OMA.Erdos1052Z11NineSuppliedPairActualCorrection
