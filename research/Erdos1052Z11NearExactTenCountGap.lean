import Erdos1052Z11NearFourthGapBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenCountGap

open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open private W from Erdos1052Z11Without240283
open private weight_ratio from Erdos1052Z11FifthPrefixGapSieve
open private ratio_lt_of_floor from Erdos1052Z11NearFourthGapBound

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

private theorem W_pow_le {k L : ℕ} (hL : 0 < L)
    (hLoss : (k : ℚ) / ((L : ℚ) + 1) < 1) :
    W L ^ k ≤ 1 / (1 - (k : ℚ) / ((L : ℚ) + 1)) := by
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL
  have hPos : (0 : ℚ) < (L : ℚ) + 1 := by positivity
  have hWPos : 0 < W L := by unfold W; positivity
  have hRecip : (W L)⁻¹ = 1 + -(1 / ((L : ℚ) + 1)) := by
    rw [weight_ratio hL, inv_div, Nat.cast_add, Nat.cast_one, ← sub_eq_add_neg, one_sub_div hPos.ne']
    ring
  have hArg : (-2 : ℚ) ≤ -(1 / ((L : ℚ) + 1)) := by
    apply neg_le_neg
    apply (div_le_iff₀ hPos).mpr
    linarith
  have hLinear : 1 + (k : ℚ) * -(1 / ((L : ℚ) + 1)) =
      1 - (k : ℚ) / ((L : ℚ) + 1) := by
    ring
  have hRecipPow : 1 - (k : ℚ) / ((L : ℚ) + 1) ≤ (W L ^ k)⁻¹ := by
    rw [← inv_pow, hRecip, ← hLinear]
    exact one_add_mul_le_pow hArg k
  apply (le_div_iff₀ (sub_pos.mpr hLoss)).mpr
  have h := mul_le_mul_of_nonneg_left hRecipPow (pow_nonneg hWPos.le k)
  simpa only [mul_inv_cancel₀ (pow_ne_zero _ hWPos.ne')] using h

/-- The same cutoff works for up to twelve remaining weights and a threshold of at most `10^37`. -/
theorem near_count_cap_through_10_pow_37_at_twelve {A N k : ℕ}
    (hN : 0 < N) (hGap : A < 2 * N) (hT : lowerThreshold (A, N) ≤ 10 ^ 37)
    (hk : 0 < k) (hk12 : k ≤ 12) :
    let L := k * (lowerThreshold (A, N) + 2) + 1
    3 ≤ L ∧ seedRatio 414 78 * ((A : ℚ) / N) * W L ^ k < 2 := by
  let T := lowerThreshold (A, N)
  let L := k * (T + 2) + 1
  let x : ℚ := (k : ℚ) / ((L : ℚ) + 1)
  let η : ℚ := 1 / (10 ^ 76)
  let f : ℚ := ((T : ℚ) + 1) / ((T : ℚ) + 2)
  change 3 ≤ L ∧ seedRatio 414 78 * ((A : ℚ) / N) * W L ^ k < 2
  have hL : 3 ≤ L := by
    have hMul : 1 * (T + 2) ≤ k * (T + 2) := Nat.mul_le_mul_right _ hk
    dsimp only [L]
    omega
  refine ⟨hL, ?_⟩
  have hTPos : (0 : ℚ) < (T : ℚ) + 2 := by positivity
  have hLPos : (0 : ℚ) < (L : ℚ) + 1 := by positivity
  have hLCast : (L : ℚ) + 1 = (k : ℚ) * ((T : ℚ) + 2) + 2 := by
    simp only [L, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hK' : (k : ℚ) ≤ 12 := by exact_mod_cast hk12
  have hT' : (T : ℚ) ≤ 10 ^ 37 := by exact_mod_cast hT
  have hTUpper : (T : ℚ) + 2 ≤ (10 : ℚ) ^ 37 + 2 := add_le_add hT' le_rfl
  have hLUpper : (L : ℚ) + 1 ≤ 12 * ((10 : ℚ) ^ 37 + 2) + 2 := by
    rw [hLCast]
    exact add_le_add (mul_le_mul hK' hTUpper hTPos.le (by norm_num)) le_rfl
  have hDenUpper : ((T : ℚ) + 2) * ((L : ℚ) + 1) ≤
      ((10 : ℚ) ^ 37 + 2) * (12 * (10 ^ 37 + 2) + 2) :=
    mul_le_mul hTUpper hLUpper hLPos.le (by positivity)
  have hηNonneg : 0 ≤ η := by norm_num [η]
  have hMargin : η < 2 / (((T : ℚ) + 2) * ((L : ℚ) + 1)) := by
    apply (lt_div_iff₀ (mul_pos hTPos hLPos)).mpr
    exact (mul_le_mul_of_nonneg_left hDenUpper hηNonneg).trans_lt (by norm_num [η])
  have hLossIdentity : 1 / ((T : ℚ) + 2) - x =
      2 / (((T : ℚ) + 2) * ((L : ℚ) + 1)) := by
    dsimp only [x]
    field_simp [hTPos.ne', hLPos.ne']
    linarith only [hLCast]
  have hBudget : x + η < 1 / ((T : ℚ) + 2) := by linarith only [hLossIdentity, hMargin]
  have hInvLe : 1 / ((T : ℚ) + 2) ≤ 1 := by
    apply (div_le_iff₀ hTPos).mpr
    have hTNonneg : (0 : ℚ) ≤ T := by positivity
    linarith
  have hxLt : x < 1 := by linarith only [hBudget, hInvLe, hηNonneg]
  have hfNonneg : 0 ≤ f := by dsimp only [f]; positivity
  have hfLe : f ≤ 1 := by
    dsimp only [f]
    apply (div_le_iff₀ hTPos).mpr
    linarith
  have hfEq : f = 1 - 1 / ((T : ℚ) + 2) := by
    dsimp only [f]
    rw [one_sub_div hTPos.ne']
    ring
  have hSeed : seedRatio 414 78 ≤ 1 + η := by decide +kernel
  have hSeedBudget : seedRatio 414 78 * f < 1 - x := by
    calc
      _ ≤ (1 + η) * f := mul_le_mul_of_nonneg_right hSeed hfNonneg
      _ = f + η * f := by ring
      _ ≤ f + η := by
        have h := mul_le_mul_of_nonneg_left hfLe hηNonneg
        linarith only [h]
      _ = 1 - 1 / ((T : ℚ) + 2) + η := by rw [hfEq]
      _ < _ := by linarith only [hBudget]
  have hRatio : (A : ℚ) / N ≤ 2 * f := by
    have h := (ratio_lt_of_floor hN hGap).le
    simpa only [T, f, mul_div_assoc] using h
  have hW : 0 ≤ W L := by unfold W; positivity
  have hLeft := mul_le_mul_of_nonneg_left hRatio (seedRatio_nonneg 414 78)
  have hRight := W_pow_le (show 0 < L by omega) hxLt
  calc
    _ ≤ (seedRatio 414 78 * (2 * f)) * (1 / (1 - x)) :=
      mul_le_mul hLeft hRight (pow_nonneg hW _)
        (mul_nonneg (seedRatio_nonneg 414 78) (mul_nonneg (by norm_num) hfNonneg))
    _ = (2 * (seedRatio 414 78 * f)) / (1 - x) := by ring
    _ < _ := (div_lt_iff₀ (sub_pos.mpr hxLt)).mpr (by linarith only [hSeedBudget])

/-- A uniform cutoff from the remaining number of weights and the raw abundance floor. -/
theorem near_exact_ten_count_cap {A N k : ℕ}
    (hN : 0 < N) (hGap : A < 2 * N) (hT : lowerThreshold (A, N) ≤ 10 ^ 30)
    (hk : 0 < k) (hk10 : k ≤ 10) :
    let L := k * (lowerThreshold (A, N) + 2) + 1
    3 ≤ L ∧ seedRatio 414 78 * ((A : ℚ) / N) * W L ^ k < 2 :=
  near_count_cap_through_10_pow_37_at_twelve hN hGap (hT.trans (by decide +kernel))
    hk (hk10.trans (by decide))

#print axioms near_count_cap_through_10_pow_37_at_twelve
#print axioms near_exact_ten_count_cap

end OMA.Erdos1052Z11NearExactTenCountGap
