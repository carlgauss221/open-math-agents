import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OMA.Erdos1052Z11OrderedAbsoluteRationalGap

/-- Beyond the ordered cutoff, the raw product has a uniform positive gap from two. -/
theorem ordered_gap_of_floor {R : ℚ} {w z : ℕ} (hR : 0 ≤ R) (hR₂ : R < 2)
    (hTBound : ⌊R / (2 - R)⌋₊ ≤ 5 * 10 ^ 30)
    (hw : 0 < w) (hwz : w < z) (hwBound : w ≤ 201 * 10 ^ 29)
    (hwBig : 2 * ⌊R / (2 - R)⌋₊ + 2 < w) :
    (1 : ℚ) / 2 ^ 232 < 2 - R * (1 + 1 / (w : ℚ)) * (1 + 1 / (z : ℚ)) := by
  let T := ⌊R / (2 - R)⌋₊
  let s := (T : ℚ) + 1
  let d := s + 1
  have hd : 0 < d := by dsimp [d, s]; positivity
  have hwQ : (0 : ℚ) < w := by exact_mod_cast hw
  have hRUpper : R < 2 * s / d := by
    apply (lt_div_iff₀ hd).mpr
    have hFloor : R / (2 - R) < s := Nat.lt_floor_add_one _
    have hCross := (div_lt_iff₀ (sub_pos.mpr hR₂)).mp hFloor
    dsimp only [d]
    nlinarith only [hCross]
  have hwBigQ : 2 * s + 1 ≤ (w : ℚ) := by
    change 2 * T + 2 < w at hwBig
    dsimp only [s]
    exact_mod_cast (show 2 * (T + 1) + 1 ≤ w by omega)
  have hQuadratic : (w : ℚ) / 2 < (w : ℚ) ^ 2 - s * (2 * (w : ℚ) + 1) := by
    have hProduct := mul_le_mul_of_nonneg_right hwBigQ hwQ.le
    nlinarith only [hwBigQ, hProduct]
  have hIdentity : 2 - (2 * s / d) * (1 + 1 / (w : ℚ)) ^ 2 =
      (2 * ((w : ℚ) ^ 2 - s * (2 * (w : ℚ) + 1))) / (d * (w : ℚ) ^ 2) := by
    field_simp [hd.ne', hwQ.ne']
    dsimp only [d]
    ring
  have hGap : 1 / (d * (w : ℚ)) < 2 - (2 * s / d) * (1 + 1 / (w : ℚ)) ^ 2 := by
    rw [hIdentity]
    apply (div_lt_div_iff₀ (mul_pos hd hwQ) (mul_pos hd (pow_pos hwQ 2))).mpr
    calc
      _ = (w : ℚ) * (d * (w : ℚ)) := by ring
      _ < _ := mul_lt_mul_of_pos_right (by linarith only [hQuadratic]) (mul_pos hd hwQ)
  have hTBoundQ : (T : ℚ) ≤ 5 * 10 ^ 30 := by exact_mod_cast hTBound
  have hwBoundQ : (w : ℚ) ≤ 201 * 10 ^ 29 := by exact_mod_cast hwBound
  have hdBound : d ≤ 5 * 10 ^ 30 + 2 := by
    dsimp only [d, s]
    linarith only [hTBoundQ]
  have hDenBound : d * (w : ℚ) < 2 ^ 232 :=
    (mul_le_mul hdBound hwBoundQ hwQ.le (by positivity)).trans_lt
      (by decide +kernel : ((5 * 10 ^ 30 + 2 : ℚ) * (201 * 10 ^ 29)) < 2 ^ 232)
  have hScale : (1 : ℚ) / 2 ^ 232 < 1 / (d * (w : ℚ)) :=
    one_div_lt_one_div_of_lt (mul_pos hd hwQ) hDenBound
  have hOrderQ : (w : ℚ) ≤ z := by exact_mod_cast hwz.le
  have hWeight : (1 : ℚ) + 1 / (z : ℚ) ≤ 1 + 1 / (w : ℚ) :=
    add_le_add_right (one_div_le_one_div_of_le hwQ hOrderQ) _
  have hUpper : R * (1 + 1 / (w : ℚ)) * (1 + 1 / (z : ℚ)) ≤
      (2 * s / d) * (1 + 1 / (w : ℚ)) ^ 2 := calc
    _ ≤ R * (1 + 1 / (w : ℚ)) * (1 + 1 / (w : ℚ)) :=
      mul_le_mul_of_nonneg_left hWeight (mul_nonneg hR (by positivity))
    _ = R * (1 + 1 / (w : ℚ)) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hRUpper.le (sq_nonneg _)
  exact hScale.trans (hGap.trans_le (sub_le_sub_left hUpper 2))

/-- An equivalent formulation in the unreduced numerator and denominator of the prefix. -/
theorem ordered_gap_of_pair {A B w z : ℕ} (hGap : A < 2 * B)
    (hTBound : A / (2 * B - A) ≤ 5 * 10 ^ 30)
    (hw : 0 < w) (hwz : w < z) (hwBound : w ≤ 201 * 10 ^ 29)
    (hwBig : 2 * (A / (2 * B - A)) + 2 < w) :
    (1 : ℚ) / 2 ^ 232 <
      2 - ((A : ℚ) / B) * (1 + 1 / (w : ℚ)) * (1 + 1 / (z : ℚ)) := by
  have hB : (0 : ℚ) < B := by exact_mod_cast (show 0 < B by omega)
  have hGapQ : (A : ℚ) < 2 * (B : ℚ) := by exact_mod_cast hGap
  have hR : (A : ℚ) / B < 2 := (div_lt_iff₀ hB).mpr hGapQ
  have hRatio : ((A : ℚ) / B) / (2 - (A : ℚ) / B) = (A : ℚ) / ((2 * B - A : ℕ) : ℚ) := by
    rw [Nat.cast_sub hGap.le]
    push_cast
    field_simp [hB.ne', (sub_pos.mpr hR).ne', (sub_pos.mpr hGapQ).ne']
  have hFloor : ⌊((A : ℚ) / B) / (2 - (A : ℚ) / B)⌋₊ = A / (2 * B - A) := by
    rw [hRatio, Rat.natFloor_natCast_div_natCast]
  exact ordered_gap_of_floor (by positivity) hR (by simpa only [hFloor] using hTBound)
    hw hwz hwBound (by simpa only [hFloor] using hwBig)

end OMA.Erdos1052Z11OrderedAbsoluteRationalGap
