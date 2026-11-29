import Erdos1052Z11SingleExteriorGap
import Erdos1052Z11ExtendedPrimePureTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourthPrefixGapBands

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open OMA.Erdos1052Z11ExtendedPrimePureTail (extendedPureTailBound)
open private W B weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

private theorem prefix_weight_antitone {b p q r s lp lq lr ls : ℕ}
    (hlp : 0 < lp) (hp : lp ≤ p) (hlq : 0 < lq) (hq : lq ≤ q)
    (hlr : 0 < lr) (hr : lr ≤ r) (hls : 0 < ls) (hs : ls ≤ s) :
    seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) * W p * W q * W r * W s ≤
      seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
        W lp * W lq * W lr * W ls := by
  let base := seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x)
  have hW (x : ℕ) : 0 ≤ W x := zero_le_one.trans (weight_one x)
  have hBase : 0 ≤ base := mul_nonneg (seedRatio_nonneg _ _) (Finset.prod_nonneg fun x _ => hW x)
  have step {x y : ℚ} {u v : ℕ} (hxy : x ≤ y) (hy : 0 ≤ y) (hv : 0 < v) (hvu : v ≤ u) :
      x * W u ≤ y * W v :=
    mul_le_mul hxy (weight_antitone_of_pos hv hvu) (hW u) hy
  have h1 := step (le_refl base) hBase hlp hp
  have h2nonneg := mul_nonneg hBase (hW lp)
  have h2 := step h1 h2nonneg hlq hq
  have h3nonneg := mul_nonneg h2nonneg (hW lq)
  have h3 := step h2 h3nonneg hlr hr
  exact step h3 (mul_nonneg h3nonneg (hW lr)) hls hs

/-- Each of the four bands gives the same strict separation from two. -/
theorem fourth_prefix_gap_of_band {b p q r s : ℕ} (hb : b ∈ partners)
    (hpFloor : 58922351164924629223 ≤ p) (hqFloor : 62331255119565671263 ≤ q)
    (hrFloor : 70243201813508792023 ≤ r) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hBand : 90000000000000000000 ≤ p ∨ 100000000000000000000 ≤ q ∨
      130000000000000000000 ≤ r ∨ 648147725985517666303 ≤ s) :
    seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W p * W q * W r * W s ≤ (2 : ℚ) - 12 / 10 ^ 23 := by
  have checked : ∀ b ∈ partners,
      (seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
        W 90000000000000000000 * W 90000000000000000000 *
        W 90000000000000000000 * W 90000000000000000000 ≤ (2 : ℚ) - 12 / 10 ^ 23) ∧
      (seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
        W 58922351164924629223 * W 100000000000000000000 * W 100000000000000000000 *
        W 100000000000000000000 ≤ (2 : ℚ) - 12 / 10 ^ 23) ∧
      (seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
        W 58922351164924629223 * W 62331255119565671263 * W 130000000000000000000 *
        W 130000000000000000000 ≤ (2 : ℚ) - 12 / 10 ^ 23) ∧
      (seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
        W 58922351164924629223 * W 62331255119565671263 * W 70243201813508792023 *
        W 648147725985517666303 ≤ (2 : ℚ) - 12 / 10 ^ 23) := by
    decide +kernel
  obtain ⟨hpCap, hqCap, hrCap, hsCap⟩ := checked b hb
  rcases hBand with hp | hq | hr | hs
  · have hq := hp.trans hpq.le
    have hr := hq.trans hqr.le
    exact (prefix_weight_antitone (b := b) (by decide) hp (by decide) hq (by decide) hr
      (by decide) (hr.trans hrs.le)).trans hpCap
  · have hr := hq.trans hqr.le
    exact (prefix_weight_antitone (b := b) (by decide) hpFloor (by decide) hq (by decide) hr
      (by decide) (hr.trans hrs.le)).trans hqCap
  · exact (prefix_weight_antitone (b := b) (by decide) hpFloor (by decide) hqFloor (by decide) hr
      (by decide) (hr.trans hrs.le)).trans hrCap
  · exact (prefix_weight_antitone (b := b) (by decide) hpFloor (by decide) hqFloor
      (by decide) hrFloor (by decide) hs).trans hsCap

theorem prefix_gap_tail_cap :
    ((2 : ℚ) - 12 / 10 ^ 23) *
      (B 1200000000000000000000000 ^ 21 * extendedPureTailBound 1200000000000000000000000) < 2 := by
  decide +kernel

end OMA.Erdos1052Z11FourthPrefixGapBands
