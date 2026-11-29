import Erdos1052Z11SingleExteriorGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixthPrefixGapLarge

open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap

/-- The known gaps through the fourth and fifth primes give the sixth gap
above either of the two cutoffs. -/
theorem six_prefix_gap_of_large {t u : ℕ} {A : ℚ} (hA : 0 ≤ A)
    (hGap4 : A ≤ 2 - 12 / (10 : ℚ) ^ 23)
    (hGap5 : A * W t ≤ 2 - 6 / (10 : ℚ) ^ 24) (htu : t ≤ u)
    (hLarge : 67000000000000000000000 ≤ t ∨ 1100000000000000000000000 ≤ u) :
    A * W t * W u ≤ 2 - 9 / (10 : ℚ) ^ 26 := by
  have hW (x : ℕ) : 0 ≤ W x := zero_le_one.trans (weight_one x)
  rcases hLarge with ht | hu
  · have hT := weight_antitone_of_pos (by decide : 0 < 67000000000000000000000) ht
    have hU := weight_antitone_of_pos (by decide : 0 < 67000000000000000000000) (ht.trans htu)
    calc
      A * W t * W u ≤ A * W 67000000000000000000000 * W 67000000000000000000000 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT hA) hU (hW u) (mul_nonneg hA (hW _))
      _ ≤ (2 - 12 / (10 : ℚ) ^ 23) * W 67000000000000000000000 * W 67000000000000000000000 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGap4 (hW _)) (hW _)
      _ ≤ 2 - 9 / (10 : ℚ) ^ 26 := by decide +kernel
  · have hU := weight_antitone_of_pos (by decide : 0 < 1100000000000000000000000) hu
    calc
      A * W t * W u ≤ (2 - 6 / (10 : ℚ) ^ 24) * W 1100000000000000000000000 :=
        mul_le_mul hGap5 hU (hW u) (by decide +kernel)
      _ ≤ 2 - 9 / (10 : ℚ) ^ 26 := by decide +kernel

end OMA.Erdos1052Z11SixthPrefixGapLarge
