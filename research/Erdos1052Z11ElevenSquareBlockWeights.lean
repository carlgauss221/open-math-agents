import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11ElevenSquareBlockWeights

set_option exponentiation.threshold 512

/-- The first eleven block bounds the 11-adic valuation of `c + 1`. -/
theorem low_eleven_square_block_weight {q c d : ℕ}
    (hq : 191 ≤ q) (hd : d ≤ 10 ^ 304)
    (hEq : 1 + 11 ^ (2 * q) = 122 * c * d) :
    padicValNat 11 (c + 1) ≤ 293 := by
  by_contra! hWeight
  have hDvd : 11 ^ 294 ∣ c + 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : 11 ≠ 1) (Nat.succ_ne_zero c)).2 hWeight
  have hPower : (11 : ℕ) ^ 294 ∣ 11 ^ (2 * q) := Nat.pow_dvd_pow _ (by omega)
  have hSum : (122 * d) * (c + 1) = 11 ^ (2 * q) + (122 * d + 1) := by
    calc
      _ = 122 * c * d + 122 * d := by ring
      _ = _ := by rw [← hEq]; ac_rfl
  have hRem : 11 ^ 294 ∣ 122 * d + 1 := by
    apply (Nat.dvd_add_right hPower).mp
    rw [← hSum]
    exact dvd_mul_of_dvd_right hDvd (122 * d)
  have hSmall : 122 * d + 1 < 11 ^ 294 :=
    (Nat.succ_le_succ (Nat.mul_le_mul_left 122 hd)).trans_lt (by decide +kernel)
  exact hSmall.not_ge (Nat.le_of_dvd (Nat.succ_pos _) hRem)

/-- The quotient block bounds the eleven-adic valuation through its smaller
cofactor and the fact that both exponents exceed the attempted valuation. -/
theorem high_eleven_square_block_weight {q e c d : ℕ}
    (hq : 191 ≤ q) (he : 2 * q ≤ e) (hd : d ≤ 10 ^ 304)
    (hEq : 1 + 11 ^ e = (1 + 11 ^ (2 * q)) * c * d) :
    padicValNat 11 (c + 1) ≤ 291 := by
  by_contra! hWeight
  have hDvd : 11 ^ 292 ∣ c + 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : 11 ≠ 1) (Nat.succ_ne_zero c)).2 hWeight
  have hLower : (11 : ℕ) ^ 292 ∣ 11 ^ (2 * q) := Nat.pow_dvd_pow _ (by omega)
  have hUpper : (11 : ℕ) ^ 292 ∣ 11 ^ e := Nat.pow_dvd_pow _ (by omega)
  have hSum :
      ((1 + 11 ^ (2 * q)) * d) * (c + 1) = (11 ^ e + 11 ^ (2 * q) * d) + (d + 1) := by
    calc
      _ = (1 + 11 ^ (2 * q)) * c * d + (1 + 11 ^ (2 * q)) * d := by ring
      _ = _ := by rw [← hEq]; ring
  have hRem : 11 ^ 292 ∣ d + 1 := by
    apply (Nat.dvd_add_right (Nat.dvd_add hUpper (dvd_mul_of_dvd_left hLower d))).mp
    rw [← hSum]
    exact dvd_mul_of_dvd_right hDvd ((1 + 11 ^ (2 * q)) * d)
  have hSmall : d + 1 < 11 ^ 292 := (Nat.succ_le_succ hd).trans_lt (by decide +kernel)
  exact hSmall.not_ge (Nat.le_of_dvd (Nat.succ_pos _) hRem)

#print axioms low_eleven_square_block_weight
#print axioms high_eleven_square_block_weight

end OMA.Erdos1052Z11ElevenSquareBlockWeights
