import Erdos1052Z11FiveLargeElevenRefinement

namespace OMA.Erdos1052Z11SeedExponentRatios

set_option exponentiation.threshold 120000
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

/-- Integer exponent comparison using the upper rational bound for log base ten of two. -/
theorem binary_power_le_decimal {m b : ℕ} (h : 30103 * m ≤ 100000 * b) :
    (2 : ℕ) ^ m ≤ 10 ^ b := by
  apply (Nat.pow_le_pow_iff_left (n := 100000) (by decide)).mp
  calc
    ((2 : ℕ) ^ m) ^ 100000 = ((2 : ℕ) ^ 100000) ^ m := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ ((10 : ℕ) ^ 30103) ^ m :=
      Nat.pow_le_pow_left (by decide +kernel) m
    _ = (10 : ℕ) ^ (30103 * m) := (pow_mul _ _ _).symm
    _ ≤ (10 : ℕ) ^ (100000 * b) := Nat.pow_le_pow_right (by decide) h
    _ = ((10 : ℕ) ^ b) ^ 100000 := by rw [← pow_mul, Nat.mul_comm]

/-- Integer exponent comparison using the lower rational bound for log base ten of eleven. -/
theorem eleven_exponent_lt_of_power_lt_decimal {e d : ℕ} (h : (11 : ℕ) ^ e < 10 ^ d) :
    104139 * e < 100000 * d := by
  apply (Nat.pow_lt_pow_iff_right (a := 10) (by decide)).mp
  calc
    (10 : ℕ) ^ (104139 * e) = ((10 : ℕ) ^ 104139) ^ e := pow_mul _ _ _
    _ ≤ ((11 : ℕ) ^ 100000) ^ e := Nat.pow_le_pow_left (by decide +kernel) e
    _ = ((11 : ℕ) ^ e) ^ 100000 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ < ((10 : ℕ) ^ d) ^ 100000 :=
      (Nat.pow_lt_pow_iff_left (n := 100000) (by decide)).mpr h
    _ = (10 : ℕ) ^ (100000 * d) := by rw [← pow_mul, Nat.mul_comm]

/-- Compare the binary and eleven exponents through integer powers of ten. -/
theorem binary_exponent_le_of_power_le_eleven {j e : ℕ} (h : (2 : ℕ) ^ j ≤ 11 ^ e) :
    30102 * j ≤ 104140 * e := by
  apply (Nat.pow_le_pow_iff_right (a := 10) (by decide)).mp
  calc
    (10 : ℕ) ^ (30102 * j) = ((10 : ℕ) ^ 30102) ^ j := pow_mul _ _ _
    _ ≤ ((2 : ℕ) ^ 100000) ^ j := Nat.pow_le_pow_left (by decide +kernel) j
    _ = ((2 : ℕ) ^ j) ^ 100000 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ ((11 : ℕ) ^ e) ^ 100000 :=
      (Nat.pow_le_pow_iff_left (n := 100000) (by decide)).mpr h
    _ = ((11 : ℕ) ^ 100000) ^ e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ ((10 : ℕ) ^ 104140) ^ e := Nat.pow_le_pow_left (by decide +kernel) e
    _ = (10 : ℕ) ^ (104140 * e) := (pow_mul _ _ _).symm

#print axioms binary_power_le_decimal
#print axioms eleven_exponent_lt_of_power_lt_decimal
#print axioms binary_exponent_le_of_power_le_eleven

end OMA.Erdos1052Z11SeedExponentRatios
