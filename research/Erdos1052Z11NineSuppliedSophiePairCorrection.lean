import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineSuppliedSophiePairCorrection

set_option Elab.async false
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

private theorem supplied_pair_scale_cut : 320 * (11 : ℕ) ^ 501 * 10 ^ 508 < 2 ^ 3430 := by
  decide +kernel

/-- A supplied factor in a Sophie pair furnishes a small positive correction
that is divisible by the companion's eleven weight after addition. -/
theorem supplied_sophie_pair_correction
    {H h p q c R D F J j k l t b : ℕ}
    (hH : H = 2 ^ h) (hSquare : H ^ 2 ≤ 20 * (p * q))
    (hc : c = 1 ∨ c = 5) (hR : R = c * p * q)
    (hHPos : 0 < H) (hD : 0 < D) (hF : 0 < F) (hJ : 0 < J)
    (hCap : D * F * J ≤ 10 ^ 508) (hjl : j + l ≤ 501)
    (hP : p + 1 = 2 * 11 ^ j * D * t) (hQ : q + 1 = 2 * 11 ^ k * F)
    (hT : t + 1 = 2 ^ b * 11 ^ l * J) (hb : b + 3430 ≤ h) :
    4 * H < (11 : ℕ) ^ k ∧ c * p < H ∧ (11 : ℕ) ^ k ∣ R + c * p := by
  let U : ℕ := 2 * 11 ^ j * D
  let V : ℕ := 2 ^ b * 11 ^ l * J
  let K : ℕ := 2 ^ b * 11 ^ 501 * 10 ^ 508
  change p + 1 = U * t at hP
  change t + 1 = V at hT
  have hC : c ≤ 5 := by rcases hc with rfl | rfl <;> decide
  have hCapPos : 0 < (10 : ℕ) ^ 508 :=
    (Nat.mul_pos (Nat.mul_pos hD hF) hJ).trans_le hCap
  have hKPos : 0 < K := Nat.mul_pos (by positivity : 0 < (2 : ℕ) ^ b * 11 ^ 501) hCapPos
  have hScale : 320 * K < H := calc
    _ = 2 ^ b * (320 * 11 ^ 501 * 10 ^ 508) := by dsimp only [K]; ac_rfl
    _ < 2 ^ b * 2 ^ 3430 := Nat.mul_lt_mul_of_pos_left supplied_pair_scale_cut (by positivity)
    _ = 2 ^ (b + 3430) := (pow_add 2 b 3430).symm
    _ ≤ 2 ^ h := Nat.pow_le_pow_right Nat.zero_lt_two hb
    _ = H := hH.symm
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
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hPow) hCap))
  have hWeight : 4 * H < (11 : ℕ) ^ k := by
    apply (mul_lt_mul_iff_right₀ hHPos).mp
    calc
      H * (4 * H) = 4 * H ^ 2 := by ring
      _ ≤ 4 * (20 * (p * q)) := Nat.mul_le_mul_left _ hSquare
      _ ≤ 4 * (20 * (4 * K * 11 ^ k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPairBound)
      _ = (320 * K) * 11 ^ k := by ring
      _ < H * 11 ^ k := Nat.mul_lt_mul_of_pos_right hScale (by positivity)
  have hDJ : D * J ≤ 10 ^ 508 := calc
    _ ≤ (D * J) * F := Nat.le_mul_of_pos_right _ hF
    _ = D * F * J := by ac_rfl
    _ ≤ _ := hCap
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

#print axioms supplied_sophie_pair_correction

end OMA.Erdos1052Z11NineSuppliedSophiePairCorrection
