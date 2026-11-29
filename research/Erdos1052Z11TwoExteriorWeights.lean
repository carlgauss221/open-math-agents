import Erdos1052Z11SingleExteriorGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoExteriorWeights

open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_le)
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap

/-- If two ordered exterior primes account for the remaining abundance, the smaller
lies below the fixed cutoff whenever the core has the stated gap. -/
theorem two_exterior_weight_cutoff {m e t u : ℕ} {A : ℚ}
    (hA : 0 ≤ A) (hCap : seedRatio 382 78 * A ≤ (2 : ℚ) - 12 / 10 ^ 23)
    (hm : 382 ≤ m) (he : 78 ≤ e) (htu : t ≤ u)
    (hEq : seedRatio m e * A * W t * W u = 2) :
    t < 34000000000000000000000 := by
  by_contra h
  have hFloor : 34000000000000000000000 ≤ t := Nat.le_of_not_gt h
  have hBase := (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hA).trans hCap
  have hT := weight_antitone_of_pos (by decide) hFloor
  have hU := weight_antitone_of_pos (by decide) (hFloor.trans htu)
  have hGap : (0 : ℚ) ≤ 2 - 12 / 10 ^ 23 := by decide +kernel
  have hW (r : ℕ) : 0 ≤ W r := zero_le_one.trans (weight_one r)
  have hBound := mul_le_mul (mul_le_mul hBase hT (hW t) hGap) hU (hW u)
    (mul_nonneg hGap (hW 34000000000000000000000))
  have hNumeric : ((2 : ℚ) - 12 / 10 ^ 23) *
      W 34000000000000000000000 * W 34000000000000000000000 < 2 := by
    decide +kernel
  exact (lt_of_le_of_lt hBound hNumeric).ne hEq

end OMA.Erdos1052Z11TwoExteriorWeights
