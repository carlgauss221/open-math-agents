import Mathlib.Algebra.Order.Ring.Nat

namespace OMA.Erdos1052Z11LargeCoprimeBinaryQuotient

/-- A divisor bounded by the product of two binary seeds leaves a large quotient at the product index. -/
theorem large_coprime_binary_quotient {a b d : ℕ}
    (ha : 2503 ≤ a) (hb : 2503 ≤ b) (hd : 0 < d)
    (hdUpper : d ≤ (2 ^ (2 * a) + 1) * (2 ^ (2 * b) + 1))
    (hdDvd : d ∣ 2 ^ (2 * (a * b)) + 1) :
    ((10 : ℕ) ^ 107) ^ 14 < (2 ^ (2 * (a * b)) + 1) / d := by
  have hSeed (j : ℕ) : (2 : ℕ) ^ (2 * j) + 1 ≤ 2 ^ (2 * j + 1) := by
    have hPos := Nat.pow_pos (n := 2 * j) Nat.zero_lt_two
    rw [pow_succ]
    omega
  have hDLe : d ≤ (2 : ℕ) ^ (2 * a + 1 + (2 * b + 1)) := by
    rw [pow_add]
    exact hdUpper.trans (Nat.mul_le_mul (hSeed a) (hSeed b))
  have hGap : 5003 + (2 * a + 1 + (2 * b + 1)) ≤ 2 * (a * b) := by
    have h₁ := Nat.mul_le_mul_left a (show 3 ≤ b by omega)
    have h₂ := Nat.mul_le_mul_right b (show 3 ≤ a by omega)
    omega
  apply (Nat.lt_div_iff_mul_lt_of_dvd hd.ne' hdDvd).mpr
  have hScale : ((10 : ℕ) ^ 107) ^ 14 ≤ (2 : ℕ) ^ 5003 := by decide +kernel
  calc
    _ ≤ (2 : ℕ) ^ 5003 * 2 ^ (2 * a + 1 + (2 * b + 1)) := Nat.mul_le_mul hScale hDLe
    _ = 2 ^ (5003 + (2 * a + 1 + (2 * b + 1))) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (2 * (a * b)) := Nat.pow_le_pow_right Nat.zero_lt_two hGap
    _ < 2 ^ (2 * (a * b)) + 1 := Nat.lt_succ_self _

end OMA.Erdos1052Z11LargeCoprimeBinaryQuotient
