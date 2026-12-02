import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11NineFourShortElevenCutArithmetic

set_option Elab.async false
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 70000

private theorem cap_at_18595 :
    (244 * 320 * (10 : ℕ) ^ 508) ^ 2 * 2 ^ (3 * 18595 - 771) * 11 ^ 1982 ≤ 11 ^ 18870 := by
  decide +kernel

/-- The common cofactor power bound puts the eleven exponent in a short
window when the binary valuation is below 37194. -/
theorem nine_four_short_eleven_cap_of_joint_power {m e : ℕ}
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hm : m < 37194)
    (hPower : (11 : ℕ) ^ e <
      (244 * 320 * 10 ^ 508) ^ 2 * 2 ^ (3 * (m / 2) - 771) * 11 ^ 1982) :
    e ≤ 18866 := by
  have hu : m / 2 ≤ 18595 := by omega
  have hBin : (2 : ℕ) ^ (3 * (m / 2) - 771) ≤ 2 ^ (3 * 18595 - 771) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 hu) _)
  have hBound := Nat.le_trans (Nat.mul_le_mul_right (11 ^ 1982)
    (Nat.mul_le_mul_left ((244 * 320 * (10 : ℕ) ^ 508) ^ 2) hBin)) cap_at_18595
  by_contra hLarge
  have hLow : (11 : ℕ) ^ 18870 ≤ 11 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.not_lt_of_ge (Nat.le_trans hBound hLow) hPower

#print axioms nine_four_short_eleven_cap_of_joint_power

end OMA.Erdos1052Z11NineFourShortElevenCutArithmetic
