import Erdos1052Z11FifthPrefixGapBands
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SevenPrefixGapBands

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta)
open private W B weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private five_weights_antitone from Erdos1052Z11FifthPrefixGapBands

set_option maxRecDepth 14000
set_option maxHeartbeats 6500000

private theorem weight_nonnegative (p : ℕ) : 0 ≤ W p :=
  zero_le_one.trans (weight_one p)

private theorem seven_weights_antitone {b p q r s t u v lp lq lr ls lt lu lv : ℕ}
    (hlp : 0 < lp) (hp : lp ≤ p) (hlq : 0 < lq) (hq : lq ≤ q)
    (hlr : 0 < lr) (hr : lr ≤ r) (hls : 0 < ls) (hs : ls ≤ s)
    (hlt : 0 < lt) (ht : lt ≤ t) (hlu : 0 < lu) (hu : lu ≤ u)
    (hlv : 0 < lv) (hv : lv ≤ v) :
    seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W p * W q * W r * W s * W t * W u * W v ≤
    seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W lp * W lq * W lr * W ls * W lt * W lu * W lv := by
  have hBase : 0 ≤ seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) :=
    mul_nonneg (seedRatio_nonneg _ _) (Finset.prod_nonneg fun x _ => weight_nonnegative x)
  have hFiveNonnegative : 0 ≤ seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W lp * W lq * W lr * W ls * W lt :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hBase
      (weight_nonnegative lp)) (weight_nonnegative lq)) (weight_nonnegative lr))
        (weight_nonnegative ls)) (weight_nonnegative lt)
  have hFive := five_weights_antitone (b := b) hlp hp hlq hq hlr hr hls hs hlt ht
  have hSix := mul_le_mul hFive (weight_antitone_of_pos hlu hu) (weight_nonnegative u)
    hFiveNonnegative
  exact mul_le_mul hSix (weight_antitone_of_pos hlv hv) (weight_nonnegative v)
    (mul_nonneg hFiveNonnegative (weight_nonnegative lu))

/-- A large value among the first four exterior primes gives a gap through the seventh. -/
theorem seven_prefix_gap_of_early {b p q r s t u v : ℕ} (hb : b ∈ partners)
    (hpFloor : 58922351164924629223 ≤ p) (hqFloor : 62331255119565671263 ≤ q)
    (hrFloor : 70243201813508792023 ≤ r) (_hsFloor : 111400390403704158943 ≤ s)
    (_htFloor : 117845041088275939327 ≤ t) (huFloor : 177917354031751407391 ≤ u)
    (hvFloor : 202913604079687311403 ≤ v)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u) (huv : u < v)
    (hLarge : 132000000000000000000 ≤ p ∨ 186000000000000000000 ≤ q ∨
      316000000000000000000 ≤ r ∨ 2500000000000000000000 ≤ s) :
    seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W p * W q * W r * W s * W t * W u * W v ≤ 2 - 1 / (10 : ℚ) ^ 26 := by
  rcases hLarge with hp | hq | hr | hs
  · have hCap : ∀ c ∈ partners,
        seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 c, W x) *
          W 132000000000000000000 * W 132000000000000000000 * W 132000000000000000000 * W 132000000000000000000 *
          W 132000000000000000000 * W 177917354031751407391 * W 202913604079687311403 ≤
            2 - 1 / (10 : ℚ) ^ 26 := by decide +kernel
    have hq := hp.trans hpq.le
    have hr := hq.trans hqr.le
    have hs := hr.trans hrs.le
    have ht := hs.trans hst.le
    exact (seven_weights_antitone (b := b)
      (by decide) hp (by decide) hq (by decide) hr
      (by decide) hs (by decide) ht (by decide) huFloor
      (by decide) hvFloor).trans (hCap b hb)
  · have hCap : ∀ c ∈ partners,
        seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 c, W x) *
          W 58922351164924629223 * W 186000000000000000000 * W 186000000000000000000 * W 186000000000000000000 *
          W 186000000000000000000 * W 186000000000000000000 * W 202913604079687311403 ≤
            2 - 1 / (10 : ℚ) ^ 26 := by decide +kernel
    have hr := hq.trans hqr.le
    have hs := hr.trans hrs.le
    have ht := hs.trans hst.le
    have hu := ht.trans htu.le
    exact (seven_weights_antitone (b := b)
      (by decide) hpFloor (by decide) hq (by decide) hr
      (by decide) hs (by decide) ht (by decide) hu
      (by decide) hvFloor).trans (hCap b hb)
  · have hCap : ∀ c ∈ partners,
        seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 c, W x) *
          W 58922351164924629223 * W 62331255119565671263 * W 316000000000000000000 * W 316000000000000000000 *
          W 316000000000000000000 * W 316000000000000000000 * W 316000000000000000000 ≤
            2 - 1 / (10 : ℚ) ^ 26 := by decide +kernel
    have hs := hr.trans hrs.le
    have ht := hs.trans hst.le
    have hu := ht.trans htu.le
    have hv := hu.trans huv.le
    exact (seven_weights_antitone (b := b)
      (by decide) hpFloor (by decide) hqFloor (by decide) hr
      (by decide) hs (by decide) ht (by decide) hu
      (by decide) hv).trans (hCap b hb)
  · have hCap : ∀ c ∈ partners,
        seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 c, W x) *
          W 58922351164924629223 * W 62331255119565671263 * W 70243201813508792023 * W 2500000000000000000000 *
          W 2500000000000000000000 * W 2500000000000000000000 * W 2500000000000000000000 ≤
            2 - 1 / (10 : ℚ) ^ 26 := by decide +kernel
    have ht := hs.trans hst.le
    have hu := ht.trans htu.le
    have hv := hu.trans huv.le
    exact (seven_weights_antitone (b := b)
      (by decide) hpFloor (by decide) hqFloor (by decide) hrFloor
      (by decide) hs (by decide) ht (by decide) hu
      (by decide) hv).trans (hCap b hb)

/-- A large fifth, sixth, or seventh exterior prime preserves a gap through the seventh. -/
theorem seven_prefix_gap_of_late {t u v : ℕ} {A : ℚ}
    (hGap4 : A ≤ 2 - 12 / (10 : ℚ) ^ 23)
    (hGap5 : A * W t ≤ 2 - 6 / (10 : ℚ) ^ 24)
    (hGap6 : A * W t * W u ≤ 2 - 9 / (10 : ℚ) ^ 26) (htu : t ≤ u) (huv : u ≤ v)
    (hLarge : 51000000000000000000000 ≤ t ∨
      700000000000000000000000 ≤ u ∨ 25000000000000000000000000 ≤ v) :
    A * W t * W u * W v ≤ 2 - 1 / (10 : ℚ) ^ 26 := by
  rcases hLarge with ht | hu | hv
  · let L : ℕ := 51000000000000000000000
    have hD : 0 ≤ (2 : ℚ) - 12 / 10 ^ 23 := by decide +kernel
    have hT := weight_antitone_of_pos (by decide : 0 < L) ht
    have hU := weight_antitone_of_pos (by decide : 0 < L) (ht.trans htu)
    have hV := weight_antitone_of_pos (by decide : 0 < L) (ht.trans (htu.trans huv))
    calc
      A * W t * W u * W v ≤ (2 - 12 / (10 : ℚ) ^ 23) * W t * W u * W v :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGap4 (weight_nonnegative t))
            (weight_nonnegative u)) (weight_nonnegative v)
      _ ≤ (2 - 12 / (10 : ℚ) ^ 23) * W L * W L * W L := by
        have hDL := mul_nonneg hD (weight_nonnegative L)
        exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hT hD) hU (weight_nonnegative u) hDL)
          hV (weight_nonnegative v) (mul_nonneg hDL (weight_nonnegative L))
      _ ≤ 2 - 1 / (10 : ℚ) ^ 26 := by decide +kernel
  · let L : ℕ := 700000000000000000000000
    have hD : 0 ≤ (2 : ℚ) - 6 / 10 ^ 24 := by decide +kernel
    have hU := weight_antitone_of_pos (by decide : 0 < L) hu
    have hV := weight_antitone_of_pos (by decide : 0 < L) (hu.trans huv)
    calc
      A * W t * W u * W v ≤ (2 - 6 / (10 : ℚ) ^ 24) * W L * W L :=
        mul_le_mul (mul_le_mul hGap5 hU (weight_nonnegative u) hD) hV (weight_nonnegative v)
          (mul_nonneg hD (weight_nonnegative L))
      _ ≤ 2 - 1 / (10 : ℚ) ^ 26 := by decide +kernel
  · have hV := weight_antitone_of_pos (by decide : 0 < 25000000000000000000000000) hv
    calc
      A * W t * W u * W v ≤ (2 - 9 / (10 : ℚ) ^ 26) * W 25000000000000000000000000 :=
        mul_le_mul hGap6 hV (weight_nonnegative v) (by decide +kernel)
      _ ≤ 2 - 1 / (10 : ℚ) ^ 26 := by decide +kernel

theorem tailDelta_6e28_lt_one :
    tailDelta 60000000000000000000000000000 30 < 1 := by
  decide +kernel

theorem seventh_prefix_gap_tail_cap :
    ((2 : ℚ) - 1 / 10 ^ 26) *
      (B 60000000000000000000000000000 ^ 24 *
         (1 / (1 - tailDelta 60000000000000000000000000000 30))) < 2 := by
  decide +kernel

end OMA.Erdos1052Z11SevenPrefixGapBands
