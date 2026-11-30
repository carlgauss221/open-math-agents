import Mathlib

namespace OMA.Erdos1052Z11FifthGapToRatio

set_option exponentiation.threshold 512

/-- A small positive abundance gap gives a one-sided rational approximation. -/
theorem fifth_gap_to_ratio {A B Y Q : ℕ}
    (hD : 0 < 2 * B - A) (hB : 0 < B) (hY : 0 < Y) (hQ : 0 < Q)
    (hThreshold : A / (2 * B - A) < 10 ^ 30)
    (hGapPos : 0 < 2 - ((A : ℚ) / B) * (((Y : ℚ) + Q) / Y))
    (hGapTiny : 2 - ((A : ℚ) / B) * (((Y : ℚ) + Q) / Y) < 1 / (10 : ℚ) ^ 428) :
    let D := 2 * B - A
    (A : ℚ) / D < (Y : ℚ) / Q ∧ (Y : ℚ) / Q < (A : ℚ) / D + 1 / (10 : ℚ) ^ 367 := by
  let D := 2 * B - A
  let L : ℚ := 10 ^ 30
  let r : ℚ := (A : ℚ) / D
  let y : ℚ := (Y : ℚ) / Q
  let scale : ℚ := (B : ℚ) / D
  let gap : ℚ := 2 - ((A : ℚ) / B) * (((Y : ℚ) + Q) / Y)
  have hDr : 0 < (D : ℚ) := by exact_mod_cast hD
  have hBr : 0 < (B : ℚ) := by exact_mod_cast hB
  have hYr : 0 < (Y : ℚ) := by exact_mod_cast hY
  have hQr : 0 < (Q : ℚ) := by exact_mod_cast hQ
  have hyPos : 0 < y := div_pos hYr hQr
  have hScalePos : 0 < scale := div_pos hBr hDr
  have hBelow : A < 2 * B := by omega
  have hSumNat : D + A = 2 * B := Nat.sub_add_cancel hBelow.le
  have hSum : (D : ℚ) + A = 2 * (B : ℚ) := by exact_mod_cast hSumNat
  have hrL : r < L := by
    apply (div_lt_iff₀ hDr).mpr
    change (A : ℚ) < (10 : ℚ) ^ 30 * D
    exact_mod_cast (Nat.div_lt_iff_lt_mul hD).mp hThreshold
  have hScaleEq : scale = (r + 1) / 2 := by
    dsimp only [scale, r]
    field_simp [ne_of_gt hDr]
    linarith only [hSum]
  have hLOne : 1 ≤ L := by decide +kernel
  have hScaleLt : scale < L := by
    rw [hScaleEq]
    linarith only [hrL, hLOne]
  have hDifference : y - r = gap * scale * y := calc
    _ = ((D : ℚ) * Y - A * Q) / (D * Q) := by
      dsimp only [y, r]
      field_simp [ne_of_gt hDr, ne_of_gt hQr]
    _ = (2 * (B : ℚ) * Y - A * (Y + Q)) / (D * Q) := by
      congr 1
      linear_combination (Y : ℚ) * hSum
    _ = _ := by
      dsimp only [gap, scale, y]
      field_simp [ne_of_gt hBr, ne_of_gt hDr, ne_of_gt hQr, ne_of_gt hYr]
  have hLower : r < y := by
    apply sub_pos.mp
    rw [hDifference]
    exact mul_pos (mul_pos hGapPos hScalePos) hyPos
  have hScaleBound : gap * scale < (1 / (10 : ℚ) ^ 428) * L := calc
    _ < (1 / (10 : ℚ) ^ 428) * scale := mul_lt_mul_of_pos_right hGapTiny hScalePos
    _ ≤ (1 / (10 : ℚ) ^ 428) * L := mul_le_mul_of_nonneg_left hScaleLt.le (by positivity)
  have hHalf : gap * scale < 1 / 2 :=
    hScaleBound.trans (by decide +kernel : (1 / (10 : ℚ) ^ 428) * L < 1 / 2)
  have hDiffHalf : y - r < (1 / 2 : ℚ) * y := by
    rw [hDifference]
    exact mul_lt_mul_of_pos_right hHalf hyPos
  have hyL : y < 2 * L := by linarith only [hDiffHalf, hrL]
  have hDiffTiny : y - r < 1 / (10 : ℚ) ^ 367 := calc
    _ = gap * scale * y := hDifference
    _ < ((1 / (10 : ℚ) ^ 428) * L) * y := mul_lt_mul_of_pos_right hScaleBound hyPos
    _ ≤ ((1 / (10 : ℚ) ^ 428) * L) * (2 * L) := by
      apply mul_le_mul_of_nonneg_left hyL.le
      dsimp only [L]
      positivity
    _ < _ := by decide +kernel
  exact ⟨hLower, by linarith only [hDiffTiny]⟩

end OMA.Erdos1052Z11FifthGapToRatio
