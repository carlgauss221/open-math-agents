import Erdos1052Z11TenPrefixRanges
import Mathlib.Data.Rat.Floor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CriticalNinthGap

open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private W from Erdos1052Z11Without240283

/-- Multiplication by a factor within delta of one fills a gap of at most twice delta. -/
theorem abundance_gap_le_of_factor_le {F R δ : ℚ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hFLo : 1 ≤ F) (hFHi : F ≤ 1 + δ)
    (hEq : F * R = 2) : 2 - R ≤ 2 * δ := by
  have hRLe : R ≤ 2 := by
    rw [← hEq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hFLo hR
  calc
    _ = (F - 1) * R := by rw [← hEq]; ring
    _ ≤ δ * R := mul_le_mul_of_nonneg_right (by linarith only [hFHi]) hR
    _ ≤ 2 * δ := by rw [mul_comm 2 δ]; exact mul_le_mul_of_nonneg_left hRLe hδ

private theorem ninth_eq_succ_of_upper_threshold {R F : ℚ} {T z : ℕ}
    (hR : 0 ≤ R) (hR₂ : R < 2) (hUpper : R / (2 - R) < (T : ℚ) + 1)
    (hzBound : z ≤ 3 * 10 ^ 37 + 7) (hzAbove : T < z)
    (hFLo : 1 ≤ F) (hFHi : F ≤ 1 + 63 / 10 ^ 130)
    (hEq : F * (R * (1 + 1 / (z : ℚ))) = 2) : z = T + 1 := by
  by_contra hNe
  have hMore : T + 2 ≤ z := by omega
  have hzPos : (0 : ℚ) < z := by exact_mod_cast (show 0 < z by omega)
  have hdPos : 0 < 2 - R := sub_pos.mpr hR₂
  have hGap : R < ((T : ℚ) + 1) * (2 - R) := (div_lt_iff₀ hdPos).mp hUpper
  have hTz : (T : ℚ) + 2 ≤ z := by exact_mod_cast hMore
  have hTzOne : (T : ℚ) + 1 ≤ (z : ℚ) - 1 := by linarith only [hTz]
  have hGapZ : R < ((z : ℚ) - 1) * (2 - R) :=
    hGap.trans_le (mul_le_mul_of_nonneg_right hTzOne hdPos.le)
  have hGapNumer : 2 < (2 - R) * (z : ℚ) := by nlinarith only [hGapZ]
  let S := R * (1 + 1 / (z : ℚ))
  have hGapFirst : (2 - R) / (z : ℚ) < 2 - S := by
    apply (div_lt_iff₀ hzPos).mpr
    have hScale : (2 - S) * (z : ℚ) = (2 - R) * (z : ℚ) - R := by
      dsimp only [S]
      field_simp [hzPos.ne']
      ring
    rw [hScale]
    nlinarith only [hGapZ]
  have hGapSecond : 2 / (z : ℚ) ^ 2 < (2 - R) / (z : ℚ) := by
    rw [pow_two, div_lt_div_iff₀ (mul_pos hzPos hzPos) hzPos]
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right hGapNumer hzPos
  have hSNonneg : 0 ≤ S := mul_nonneg hR (by positivity)
  have hUpperDiff : 2 - S ≤ 126 / 10 ^ 130 := by
    convert abundance_gap_le_of_factor_le hSNonneg (by positivity) hFLo hFHi hEq using 1
    ring
  have hzBoundQ : (z : ℚ) ≤ 3 * 10 ^ 37 + 7 := by exact_mod_cast hzBound
  have hMargin : (126 : ℚ) / 10 ^ 130 < 2 / (z : ℚ) ^ 2 := by
    apply (lt_div_iff₀ (pow_pos hzPos 2)).mpr
    calc
      _ ≤ (126 / 10 ^ 130 : ℚ) * (3 * 10 ^ 37 + 7) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hzPos.le hzBoundQ _) (by positivity)
      _ < _ := by decide +kernel
  exact (hMargin.trans (hGapSecond.trans hGapFirst)).not_ge hUpperDiff

/-- A sufficiently small multiplicative tail forces the first integer above the abundance floor. -/
theorem critical_ninth_eq_succ_of_floor {R F : ℚ} {z : ℕ}
    (hR : 0 ≤ R) (hR₂ : R < 2) (hzBound : z ≤ 3 * 10 ^ 37 + 7)
    (hzAbove : ⌊R / (2 - R)⌋₊ < z)
    (hFLo : 1 ≤ F) (hFHi : F ≤ 1 + 63 / 10 ^ 130)
    (hEq : F * (R * (1 + 1 / (z : ℚ))) = 2) : z = ⌊R / (2 - R)⌋₊ + 1 :=
  ninth_eq_succ_of_upper_threshold hR hR₂ (Nat.lt_floor_add_one _) hzBound hzAbove hFLo hFHi hEq

/-- The same gap applies directly to the natural numerator and denominator used in the prefix. -/
theorem critical_ninth_eq_succ_of_lower_threshold {A N z : ℕ} {F : ℚ}
    (hN : 0 < N) (hGap : A < 2 * N) (hzBound : z ≤ 3 * 10 ^ 37 + 7)
    (hzAbove : lowerThreshold (A, N) < z) (hFLo : 1 ≤ F) (hFHi : F ≤ 1 + 63 / 10 ^ 130)
    (hEq : F * (((A : ℚ) / N) * W z) = 2) : z = lowerThreshold (A, N) + 1 := by
  have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
  have hGapQ : (A : ℚ) < 2 * (N : ℚ) := by exact_mod_cast hGap
  have hRatioLt : (A : ℚ) / N < 2 := (div_lt_iff₀ hNQ).mpr hGapQ
  have hRatio : ((A : ℚ) / N) / (2 - (A : ℚ) / N) = (A : ℚ) / ((2 * N - A : ℕ) : ℚ) := by
    rw [Nat.cast_sub hGap.le]
    push_cast
    field_simp [hNQ.ne', (sub_pos.mpr hRatioLt).ne', (sub_pos.mpr hGapQ).ne']
  have hFloor : ⌊((A : ℚ) / N) / (2 - (A : ℚ) / N)⌋₊ = lowerThreshold (A, N) := by
    rw [hRatio]
    exact Rat.natFloor_natCast_div_natCast A (2 * N - A)
  rw [← hFloor]
  exact critical_ninth_eq_succ_of_floor (by positivity) hRatioLt hzBound
    (hFloor.symm ▸ hzAbove) hFLo hFHi (by simpa only [W] using hEq)

end OMA.Erdos1052Z11CriticalNinthGap
