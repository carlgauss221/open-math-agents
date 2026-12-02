import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineFourDistinctJointValuationCuts

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 400000

private theorem square_product_arrange (A B C D X Y Z W : ℕ) :
    ((A * B) ^ 2 * X * Y) * (C * (Z * W * D)) ^ 2 =
      (A * C * (B * D)) ^ 2 * (X * Z ^ 2) * (Y * W ^ 2) := by ring

/-- Combining the two correction bounds cancels the binary block scale. -/
theorem nine_four_distinct_joint_eleven_power_lt {m u e qY b CY CB H : ℕ}
    (hm : m = 2 * u) (huOdd : Odd u) (huLo : 9823 ≤ u)
    (hSum : qY + b ≤ m - 385) (hCap : CY * CB ≤ 10 ^ 508)
    (hH : H = 2 ^ ((u + 1) / 2)) (hHPos : 0 < H)
    (hHBound : H ≤ 320 * (2 ^ b * 11 ^ 501 * CB))
    (hYPower : (11 : ℕ) ^ e < (244 * CY) ^ 2 * 2 ^ (2 * qY) * 11 ^ 980) :
    (11 : ℕ) ^ e < (244 * 320 * 10 ^ 508) ^ 2 * 2 ^ (3 * u - 771) * 11 ^ 1982 := by
  have hHalf : (u + 1) / 2 * 2 = u + 1 := by
    have hOdd := Nat.odd_iff.mp huOdd
    omega
  have hSquare : H ^ 2 = (2 : ℕ) ^ (u + 1) := by
    rw [hH, ← pow_mul (2 : ℕ) ((u + 1) / 2) 2, hHalf]
  have hEnvelope : u + 1 + (3 * u - 771) = 2 * (m - 385) := by omega
  have hWeight : 2 * (qY + b) ≤ u + 1 + (3 * u - 771) := by
    rw [hEnvelope]
    exact Nat.mul_le_mul_left 2 hSum
  have hOrd : (244 * 320 * (CY * CB)) ^ 2 ≤ (244 * 320 * (10 : ℕ) ^ 508) ^ 2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hCap) _
  apply Nat.lt_of_mul_lt_mul_right (a := H ^ 2)
  calc
    (11 : ℕ) ^ e * H ^ 2 < ((244 * CY) ^ 2 * 2 ^ (2 * qY) * 11 ^ 980) * H ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hYPower (Nat.pow_pos hHPos)
    _ ≤ ((244 * CY) ^ 2 * 2 ^ (2 * qY) * 11 ^ 980) * (320 * (2 ^ b * 11 ^ 501 * CB)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hHBound _)
    _ = (244 * 320 * (CY * CB)) ^ 2 * 2 ^ (2 * (qY + b)) * 11 ^ 1982 := by
      rw [show 2 * (qY + b) = 2 * qY + b * 2 by omega, pow_add 2 (2 * qY) (b * 2), pow_mul 2 b 2,
        show (1982 : ℕ) = 980 + 501 * 2 by decide, pow_add 11 980 (501 * 2), pow_mul 11 501 2]
      exact square_product_arrange 244 CY 320 CB (2 ^ (2 * qY)) (11 ^ 980) (2 ^ b) (11 ^ 501)
    _ ≤ (244 * 320 * 10 ^ 508) ^ 2 * 2 ^ (u + 1 + (3 * u - 771)) * 11 ^ 1982 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hOrd (Nat.pow_le_pow_right Nat.zero_lt_two hWeight))
    _ = ((244 * 320 * 10 ^ 508) ^ 2 * 2 ^ (3 * u - 771) * 11 ^ 1982) * H ^ 2 := by
      rw [hSquare, pow_add 2 (u + 1) (3 * u - 771)]
      ac_rfl

private theorem joint_binary_floor_cut :
    (244 * 320 * (10 : ℕ) ^ 508) ^ 2 * 2 ^ (3 * 11933 - 771) * 11 ^ 1982 ≤ 11 ^ 13094 := by
  decide +kernel

private theorem joint_eleven_cap_common_cut :
    (244 * 320 * (10 : ℕ) ^ 508) ^ 2 * 2 ^ (3 * 106835 - 771) * 11 ^ 1982 ≤ 11 ^ 95394 := by
  decide +kernel

private theorem joint_eleven_cap_far_cut :
    (244 * 320 * (10 : ℕ) ^ 508) ^ 2 * 2 ^ (3 * 102441 - 771) * 11 ^ 1982 ≤ 11 ^ 91582 := by
  decide +kernel

/-- The joint power inequality forces a binary floor and both profile-specific eleven caps. -/
theorem nine_four_distinct_joint_valuation_cuts {m u e : ℕ}
    (hm : m = 2 * u) (huOdd : Odd u) (he4 : e % 4 = 2) (heLo : 13094 ≤ e)
    (hPower : (11 : ℕ) ^ e < (244 * 320 * 10 ^ 508) ^ 2 * 2 ^ (3 * u - 771) * 11 ^ 1982) :
    23870 ≤ m ∧ (m ≤ 213670 → e ≤ 95390) ∧ (m ≤ 204882 → e ≤ 91578) := by
  have hMono {v : ℕ} (hu : u ≤ v) :
      (244 * 320 * (10 : ℕ) ^ 508) ^ 2 * 2 ^ (3 * u - 771) * 11 ^ 1982 ≤
        (244 * 320 * 10 ^ 508) ^ 2 * 2 ^ (3 * v - 771) * 11 ^ 1982 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 hu) 771)))
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    have hOdd := Nat.odd_iff.mp huOdd
    have hu : u ≤ 11933 := by omega
    exact hPower.not_ge (Nat.le_trans (hMono hu) (Nat.le_trans joint_binary_floor_cut
      (Nat.pow_le_pow_right (by decide) heLo)))
  · intro hmHi
    by_contra h
    have hu : u ≤ 106835 := by omega
    have he : 95394 ≤ e := by omega
    exact hPower.not_ge (Nat.le_trans (hMono hu) (Nat.le_trans joint_eleven_cap_common_cut
      (Nat.pow_le_pow_right (by decide) he)))
  · intro hmHi
    by_contra h
    have hu : u ≤ 102441 := by omega
    have he : 91582 ≤ e := by omega
    exact hPower.not_ge (Nat.le_trans (hMono hu) (Nat.le_trans joint_eleven_cap_far_cut
      (Nat.pow_le_pow_right (by decide) he)))

#print axioms nine_four_distinct_joint_eleven_power_lt
#print axioms nine_four_distinct_joint_valuation_cuts

end OMA.Erdos1052Z11NineFourDistinctJointValuationCuts
