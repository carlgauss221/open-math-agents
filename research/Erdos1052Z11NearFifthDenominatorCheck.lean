import Mathlib

namespace OMA.Erdos1052Z11NearFifthDenominatorCheck

/-- Check the remainder of a lower rational approximation and bound its denominator. -/
def nearFifthDenominatorCheck (R : ℕ × ℕ) (b : ℕ) : Bool :=
  let D := 2 * R.2 - R.1
  let gap := (R.1 * b) % D
  decide (0 < D ∧ R.1 / D < 10 ^ 30 ∧ 0 < b ∧ b ≤ 10 ^ 182 ∧
    2 * 10 ^ 171 * gap < D)

theorem near_fifth_denominator_check_bounds {R : ℕ × ℕ} {b : ℕ}
    (hCheck : nearFifthDenominatorCheck R b = true) :
    0 < 2 * R.2 - R.1 ∧ R.1 / (2 * R.2 - R.1) < 10 ^ 30 := by
  obtain ⟨hPos, hCap, _, _, _⟩ : 0 < 2 * R.2 - R.1 ∧
      R.1 / (2 * R.2 - R.1) < 10 ^ 30 ∧ 0 < b ∧ b ≤ 10 ^ 182 ∧
      2 * 10 ^ 171 * ((R.1 * b) % (2 * R.2 - R.1)) < 2 * R.2 - R.1 :=
    of_decide_eq_true hCheck
  exact ⟨hPos, hCap⟩

set_option exponentiation.threshold 1024 in
/-- The checked remainder gives a rational gap above the threshold for all
fractions with denominator at most `10^171`. -/
theorem near_fifth_denominator_check_sound {R : ℕ × ℕ} {b Y Q : ℕ}
    (hCheck : nearFifthDenominatorCheck R b = true) (hQPos : 0 < Q) (hQBound : Q ≤ 10 ^ 171)
    (hLo : (R.1 : ℚ) / ((2 * R.2 - R.1 : ℕ) : ℚ) < (Y : ℚ) / Q)
    (hHi : (Y : ℚ) / Q ≤ (R.1 : ℚ) / ((2 * R.2 - R.1 : ℕ) : ℚ) + 1 / (10 : ℚ) ^ 367) :
    False := by
  let A := R.1
  let D := 2 * R.2 - R.1
  let a := (A * b) / D
  let r := (A * b) % D
  change (A : ℚ) / D < (Y : ℚ) / Q at hLo
  change (Y : ℚ) / Q ≤ (A : ℚ) / D + 1 / (10 : ℚ) ^ 367 at hHi
  obtain ⟨hD, _, hb, hbCap, hRemainder⟩ :
      0 < D ∧ A / D < 10 ^ 30 ∧ 0 < b ∧ b ≤ 10 ^ 182 ∧ 2 * 10 ^ 171 * r < D :=
    of_decide_eq_true hCheck
  have hDRat : (0 : ℚ) < D := by exact_mod_cast hD
  have hbRat : (0 : ℚ) < b := by exact_mod_cast hb
  have hQRat : (0 : ℚ) < Q := by exact_mod_cast hQPos
  have hEq : r + D * a = A * b := Nat.mod_add_div (A * b) D
  have hEqRat : (r : ℚ) + (D : ℚ) * a = (A : ℚ) * b := by exact_mod_cast hEq
  have hGap : (A : ℚ) / D - (a : ℚ) / b = (r : ℚ) / ((D : ℚ) * b) := by
    field_simp
    linarith only [hEqRat]
  have hApprox : (a : ℚ) / b ≤ (A : ℚ) / D := by
    have hNonneg : 0 ≤ (r : ℚ) / ((D : ℚ) * b) := by positivity
    linarith only [hGap, hNonneg]
  have hDet : a * Q + 1 ≤ Y * b := Nat.succ_le_of_lt (by
    exact_mod_cast (div_lt_div_iff₀ hbRat hQRat).mp (hApprox.trans_lt hLo))
  have hDetRat : (a : ℚ) * Q + 1 ≤ (Y : ℚ) * b := by exact_mod_cast hDet
  have hSeparated : (a : ℚ) / b + 1 / ((Q : ℚ) * b) ≤ (Y : ℚ) / Q := by
    field_simp
    linarith only [hDetRat]
  have hRemRat : (2 : ℚ) * 10 ^ 171 * r < D := by exact_mod_cast hRemainder
  have hRemSmall : (r : ℚ) / ((D : ℚ) * b) < 1 / (2 * (10 : ℚ) ^ 171 * b) := by
    apply (div_lt_div_iff₀ (mul_pos hDRat hbRat) (by positivity)).mpr
    calc
      (r : ℚ) * (2 * (10 : ℚ) ^ 171 * b) = ((2 : ℚ) * 10 ^ 171 * r) * b := by ring
      _ < (D : ℚ) * b := mul_lt_mul_of_pos_right hRemRat hbRat
      _ = 1 * ((D : ℚ) * b) := (one_mul _).symm
  have hbCapRat : (b : ℚ) ≤ 10 ^ 182 := by exact_mod_cast hbCap
  have hDeltaDen : (2 : ℚ) * 10 ^ 171 * b ≤ 10 ^ 367 := calc
    _ ≤ (2 : ℚ) * 10 ^ 171 * 10 ^ 182 := mul_le_mul_of_nonneg_left hbCapRat (by positivity)
    _ ≤ _ := by decide +kernel
  have hDeltaSmall : (1 : ℚ) / 10 ^ 367 ≤ 1 / (2 * (10 : ℚ) ^ 171 * b) :=
    one_div_le_one_div_of_le (by positivity) hDeltaDen
  have hDouble : (1 : ℚ) / (2 * 10 ^ 171 * b) + 1 / (2 * 10 ^ 171 * b) = 1 / (10 ^ 171 * b) := by
    field_simp
    ring
  have hNear : (A : ℚ) / D + 1 / 10 ^ 367 < (a : ℚ) / b + 1 / (10 ^ 171 * b) := by
    linarith only [hGap, hRemSmall, hDeltaSmall, hDouble]
  have hQCapRat : (Q : ℚ) ≤ 10 ^ 171 := by exact_mod_cast hQBound
  have hDenBound : (Q : ℚ) * b ≤ 10 ^ 171 * b := mul_le_mul_of_nonneg_right hQCapRat hbRat.le
  have hRecip : (1 : ℚ) / (10 ^ 171 * b) ≤ 1 / ((Q : ℚ) * b) :=
    one_div_le_one_div_of_le (mul_pos hQRat hbRat) hDenBound
  exact (hHi.trans_lt hNear).not_ge ((add_le_add le_rfl hRecip).trans hSeparated)

#print axioms near_fifth_denominator_check_bounds
#print axioms near_fifth_denominator_check_sound

end OMA.Erdos1052Z11NearFifthDenominatorCheck
