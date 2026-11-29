import Erdos1052Z11FourthPrefixGapBands
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FifthPrefixGapBands

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta)
open private W B weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private prefix_weight_antitone from Erdos1052Z11FourthPrefixGapBands

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

private theorem five_weights_antitone {b p q r s t lp lq lr ls lt : ℕ}
    (hlp : 0 < lp) (hp : lp ≤ p) (hlq : 0 < lq) (hq : lq ≤ q)
    (hlr : 0 < lr) (hr : lr ≤ r) (hls : 0 < ls) (hs : ls ≤ s)
    (hlt : 0 < lt) (ht : lt ≤ t) :
    seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W p * W q * W r * W s * W t ≤
    seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W lp * W lq * W lr * W ls * W lt := by
  have hW (x : ℕ) : 0 ≤ W x := zero_le_one.trans (weight_one x)
  have hBase : 0 ≤ seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) :=
    mul_nonneg (seedRatio_nonneg _ _) (Finset.prod_nonneg fun x _ => hW x)
  exact mul_le_mul (prefix_weight_antitone (b := b) hlp hp hlq hq hlr hr hls hs)
    (weight_antitone_of_pos hlt ht) (hW t)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hBase (hW lp)) (hW lq)) (hW lr)) (hW ls))

/-- Each of the five bands gives the same gap for the product through the fifth prime. -/
theorem fifth_prefix_gap_of_band {b p q r s t : ℕ} (hb : b ∈ partners)
    (hpFloor : 58922351164924629223 ≤ p) (hqFloor : 62331255119565671263 ≤ q)
    (hrFloor : 70243201813508792023 ≤ r) (hsFloor : 111400390403704158943 ≤ s)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hPrefix : seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W p * W q * W r * W s ≤ (2 : ℚ) - 12 / 10 ^ 23)
    (hBand : 100000000000000000000 ≤ p ∨ 130000000000000000000 ≤ q ∨
      200000000000000000000 ≤ r ∨ 1300000000000000000000 ≤ s ∨
        18000000000000000000000 ≤ t) :
    seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W p * W q * W r * W s * W t ≤ (2 : ℚ) - 6 / 10 ^ 24 := by
  have checked : ∀ b ∈ partners,
      (seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
        W 100000000000000000000 * W 100000000000000000000 * W 100000000000000000000 *
        W 111400390403704158943 * W 111400390403704158943 ≤ (2 : ℚ) - 6 / 10 ^ 24) ∧
      (seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
        W 58922351164924629223 * W 130000000000000000000 * W 130000000000000000000 *
        W 130000000000000000000 * W 130000000000000000000 ≤ (2 : ℚ) - 6 / 10 ^ 24) ∧
      (seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
        W 58922351164924629223 * W 62331255119565671263 * W 200000000000000000000 *
        W 200000000000000000000 * W 200000000000000000000 ≤ (2 : ℚ) - 6 / 10 ^ 24) ∧
      (seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
        W 58922351164924629223 * W 62331255119565671263 * W 70243201813508792023 *
        W 1300000000000000000000 * W 1300000000000000000000 ≤ (2 : ℚ) - 6 / 10 ^ 24) := by
    decide +kernel
  obtain ⟨hpCap, hqCap, hrCap, hsCap⟩ := checked b hb
  rcases hBand with hp | hq | hr | hs | ht
  · have hq := hp.trans hpq.le
    exact (five_weights_antitone (b := b) (by decide) hp (by decide) hq
      (by decide) (hq.trans hqr.le) (by decide) hsFloor (by decide) (hsFloor.trans hst.le)).trans hpCap
  · have hr := hq.trans hqr.le
    have hs := hr.trans hrs.le
    exact (five_weights_antitone (b := b) (by decide) hpFloor (by decide) hq (by decide) hr
      (by decide) hs (by decide) (hs.trans hst.le)).trans hqCap
  · have hs := hr.trans hrs.le
    exact (five_weights_antitone (b := b) (by decide) hpFloor (by decide) hqFloor (by decide) hr
      (by decide) hs (by decide) (hs.trans hst.le)).trans hrCap
  · exact (five_weights_antitone (b := b) (by decide) hpFloor (by decide) hqFloor
      (by decide) hrFloor (by decide) hs (by decide) (hs.trans hst.le)).trans hsCap
  · have htCap : ((2 : ℚ) - 12 / 10 ^ 23) * W 18000000000000000000000 ≤ 2 - 6 / 10 ^ 24 := by
      decide +kernel
    exact (mul_le_mul hPrefix (weight_antitone_of_pos (by decide) ht)
      (zero_le_one.trans (weight_one t)) (by decide +kernel)).trans htCap

theorem tailDelta_26_lt_one : tailDelta (10 ^ 26) 25 < 1 := by
  decide +kernel

theorem fifth_prefix_gap_tail_cap :
    ((2 : ℚ) - 6 / 10 ^ 24) *
      (B (10 ^ 26) ^ 22 * (1 / (1 - tailDelta (10 ^ 26) 25))) < 2 := by
  decide +kernel

end OMA.Erdos1052Z11FifthPrefixGapBands
