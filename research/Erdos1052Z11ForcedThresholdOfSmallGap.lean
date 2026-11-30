import Erdos1052Z11TenPrefixRanges
import Erdos1052Z11Without240283
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ForcedThresholdOfSmallGap

open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private W from Erdos1052Z11Without240283

/-- A gap below the reciprocal square of the cutoff forces the first
integer above the threshold. -/
theorem exterior_eq_threshold_succ_of_gap {R : ℕ × ℕ} {x M : ℕ}
    (hDen : 0 < R.2) (hNum : R.2 ≤ R.1) (hBelow : R.1 < 2 * R.2)
    (hx : 0 < x) (hxHi : x < M) (hThreshold : lowerThreshold R < x)
    (hGap : 2 - ((R.1 : ℚ) / R.2) * W x < 1 / (M : ℚ) ^ 2) :
    x = lowerThreshold R + 1 := by
  by_contra hNe
  let D := 2 * R.2 - R.1
  have hD : 0 < D := Nat.sub_pos_of_lt hBelow
  have hxNext : lowerThreshold R + 2 ≤ x := by omega
  have hFloor : R.1 < (lowerThreshold R + 1) * D :=
    (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self (lowerThreshold R))
  have hSlack : R.1 + D < x * D := calc
    _ < (lowerThreshold R + 1) * D + D := Nat.add_lt_add_right hFloor D
    _ = ((lowerThreshold R + 1) + 1) * D := by
      rw [Nat.add_mul (lowerThreshold R + 1) 1 D, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right D hxNext
  have hDenRat : 0 < (R.2 : ℚ) := by exact_mod_cast hDen
  have hxRat : 0 < (x : ℚ) := by exact_mod_cast hx
  have hMRat : 0 < (M : ℚ) := by exact_mod_cast hx.trans hxHi
  have hNumRat : (R.2 : ℚ) ≤ R.1 := by exact_mod_cast hNum
  have hDRat : 0 < (D : ℚ) := by exact_mod_cast hD
  have hSlackRat : (R.1 : ℚ) + D < (x : ℚ) * D := by exact_mod_cast hSlack
  have hDenSlack : (R.2 : ℚ) < (x : ℚ) * D := by linarith
  have hGapSlack : (D : ℚ) < (x : ℚ) * D - R.1 := by linarith
  have hDCast : (D : ℚ) = 2 * (R.2 : ℚ) - R.1 := by
    simp only [D, Nat.cast_sub hBelow.le, Nat.cast_mul, Nat.cast_ofNat]
  have hGapEq :
      2 - ((R.1 : ℚ) / R.2) * W x = ((x : ℚ) * D - R.1) / ((R.2 : ℚ) * x) := by
    rw [W, hDCast]
    field_simp [ne_of_gt hDenRat, ne_of_gt hxRat]
    ring
  have hGapLower : 1 / (x : ℚ) ^ 2 < 2 - ((R.1 : ℚ) / R.2) * W x := by
    rw [hGapEq]
    apply (div_lt_div_iff₀ (pow_pos hxRat 2) (mul_pos hDenRat hxRat)).2
    calc
      (1 : ℚ) * ((R.2 : ℚ) * x) = (R.2 : ℚ) * x := one_mul _
      _ < ((x : ℚ) * D) * x := mul_lt_mul_of_pos_right hDenSlack hxRat
      _ = (D : ℚ) * (x : ℚ) ^ 2 := by ring
      _ < _ := mul_lt_mul_of_pos_right hGapSlack (pow_pos hxRat 2)
  have hFloorLower : 1 / (M : ℚ) ^ 2 ≤ 1 / (x : ℚ) ^ 2 := by
    apply (div_le_div_iff₀ (pow_pos hMRat 2) (pow_pos hxRat 2)).2
    simp only [one_mul]
    have hxLe : (x : ℚ) ≤ M := by exact_mod_cast hxHi.le
    exact pow_le_pow_left₀ hxRat.le hxLe _
  exact (hFloorLower.trans_lt hGapLower).not_gt hGap

#print axioms exterior_eq_threshold_succ_of_gap

end OMA.Erdos1052Z11ForcedThresholdOfSmallGap
