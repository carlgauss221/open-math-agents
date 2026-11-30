import Erdos1052Z11SevenPrefixGapBands
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EightPrefixGapBands

open OMA.Erdos1052Z11PureSuccessorTail (tailDelta)
open private W B from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private weight_nonnegative from Erdos1052Z11SevenPrefixGapBands

set_option maxRecDepth 14000
set_option maxHeartbeats 6500000

private theorem extend_weight_le {A D : ℚ} {p L : ℕ}
    (hAD : A ≤ D) (hD : 0 ≤ D) (hL : 0 < L) (hp : L ≤ p) :
    A * W p ≤ D * W L :=
  mul_le_mul hAD (weight_antitone_of_pos hL hp) (weight_nonnegative p) hD

/-- A large value from the fifth through the eighth exterior prime preserves the eighth gap. -/
theorem eight_prefix_gap_of_late {t u v w : ℕ} {A : ℚ}
    (hGap4 : A ≤ 2 - 12 / (10 : ℚ) ^ 23)
    (hGap5 : A * W t ≤ 2 - 6 / (10 : ℚ) ^ 24)
    (hGap6 : A * W t * W u ≤ 2 - 9 / (10 : ℚ) ^ 26)
    (hGap7 : A * W t * W u * W v ≤ 2 - 1 / (10 : ℚ) ^ 26)
    (htu : t ≤ u) (huv : u ≤ v) (hvw : v ≤ w)
    (hLarge : 67000000000000000000000 ≤ t ∨ 1100000000000000000000000 ≤ u ∨
      45000000000000000000000000 ≤ v ∨ 220000000000000000000000000 ≤ w) :
    A * W t * W u * W v * W w ≤ 2 - 6 / (10 : ℚ) ^ 28 := by
  rcases hLarge with ht | hu | hv | hw
  · let L := 67000000000000000000000
    have hL : 0 < L := by decide
    have hD : 0 ≤ (2 : ℚ) - 12 / 10 ^ 23 := by decide +kernel
    have hWL := weight_nonnegative L
    have hu := ht.trans htu
    have hv := hu.trans huv
    have hw := hv.trans hvw
    have hT := extend_weight_le hGap4 hD hL ht
    have hDT := mul_nonneg hD hWL
    have hU := extend_weight_le hT hDT hL hu
    have hDU := mul_nonneg hDT hWL
    have hV := extend_weight_le hU hDU hL hv
    have hDV := mul_nonneg hDU hWL
    calc
      _ ≤ (2 - 12 / (10 : ℚ) ^ 23) * W L * W L * W L * W L := extend_weight_le hV hDV hL hw
      _ ≤ _ := by decide +kernel
  · let L := 1100000000000000000000000
    have hL : 0 < L := by decide
    have hD : 0 ≤ (2 : ℚ) - 6 / 10 ^ 24 := by decide +kernel
    have hWL := weight_nonnegative L
    have hv := hu.trans huv
    have hw := hv.trans hvw
    have hU := extend_weight_le hGap5 hD hL hu
    have hDU := mul_nonneg hD hWL
    have hV := extend_weight_le hU hDU hL hv
    have hDV := mul_nonneg hDU hWL
    calc
      _ ≤ (2 - 6 / (10 : ℚ) ^ 24) * W L * W L * W L := extend_weight_le hV hDV hL hw
      _ ≤ _ := by decide +kernel
  · let L := 45000000000000000000000000
    have hL : 0 < L := by decide
    have hD : 0 ≤ (2 : ℚ) - 9 / 10 ^ 26 := by decide +kernel
    have hV := extend_weight_le hGap6 hD hL hv
    have hDV := mul_nonneg hD (weight_nonnegative L)
    calc
      _ ≤ (2 - 9 / (10 : ℚ) ^ 26) * W L * W L := extend_weight_le hV hDV hL (hv.trans hvw)
      _ ≤ _ := by decide +kernel
  · let L := 220000000000000000000000000
    have hL : 0 < L := by decide
    have hD : 0 ≤ (2 : ℚ) - 1 / 10 ^ 26 := by decide +kernel
    calc
      _ ≤ (2 - 1 / (10 : ℚ) ^ 26) * W L := extend_weight_le hGap7 hD hL hw
      _ ≤ _ := by decide +kernel

theorem tailDelta_1e30_lt_one :
    tailDelta 1000000000000000000000000000000 30 < 1 := by
  decide +kernel

theorem eighth_prefix_gap_tail_cap :
    ((2 : ℚ) - 6 / 10 ^ 28) *
      (B 1000000000000000000000000000000 ^ 25 *
        (1 / (1 - tailDelta 1000000000000000000000000000000 30))) < 2 := by
  decide +kernel

end OMA.Erdos1052Z11EightPrefixGapBands
