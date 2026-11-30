import Erdos1052Z11NearExactTenPrefixCuts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveFourCount

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenCountBalance
  (raw_products_lt_two_of_balance cutoff_of_count_abundance)
open private W from Erdos1052Z11Without240283
open private W_pow_le from Erdos1052Z11NearExactTenCountGap
open private ratio_lt_of_floor from Erdos1052Z11NearFourthGapBound

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

/-- When four weights remain, the seed margin supports the count cutoff at larger thresholds. -/
theorem four_prime_count_cap {A N : ℕ}
    (hN : 0 < N) (hGap : A < 2 * N) (hT : lowerThreshold (A,N) ≤ 7 * 10 ^ 37) :
    let L := remainingCountCutoff 4 (A,N)
    3 ≤ L ∧ seedRatio 414 78 * ((A : ℚ) / N) * W L ^ 4 < 2 := by
  let T := lowerThreshold (A,N)
  let L := remainingCountCutoff 4 (A,N)
  let X : ℚ := (T : ℚ) + 2
  let Y : ℚ := (L : ℚ) + 1
  let η : ℚ := 1 / (10 ^ 76)
  let f : ℚ := ((T : ℚ) + 1) / X
  have hLCut : L = 4 * (T + 2) + 1 := rfl
  have hL : 3 ≤ L := by rw [hLCut]; omega
  refine ⟨hL, ?_⟩
  have hX : 0 < X := by dsimp only [X]; positivity
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hYX : Y = 4 * X + 2 := by
    simp only [X,Y,hLCut,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    ring
  have hXUpper : X ≤ 7 * 10 ^ 37 + 2 := by
    have hTQ : (T : ℚ) ≤ 7 * 10 ^ 37 := by exact_mod_cast hT
    exact add_le_add hTQ le_rfl
  have hYUpper : Y ≤ 4 * (7 * 10 ^ 37 + 2) + 2 := by rw [hYX]; linarith
  have hDenUpper : X * Y ≤ (7 * 10 ^ 37 + 2) * (4 * (7 * 10 ^ 37 + 2) + 2) :=
    mul_le_mul hXUpper hYUpper hY.le (by positivity)
  have hη : 0 ≤ η := by norm_num [η]
  have hMargin : η < 2 / (X * Y) :=
    (lt_div_iff₀ (mul_pos hX hY)).mpr
      ((mul_le_mul_of_nonneg_left hDenUpper hη).trans_lt (by norm_num [η]))
  have hLossIdentity : 1 / X - 4 / Y = 2 / (X * Y) := by
    field_simp [hX.ne',hY.ne']
    linarith only [hYX]
  have hLoss : 4 / Y < 1 := by
    apply (div_lt_iff₀ hY).mpr
    have hTNonneg : (0 : ℚ) ≤ T := by positivity
    linarith only [hYX,show X = (T : ℚ) + 2 from rfl,hTNonneg]
  have hfNonneg : 0 ≤ f := by dsimp only [f]; positivity
  have hfLe : f ≤ 1 := by
    dsimp only [f]
    apply (div_le_iff₀ hX).mpr
    linarith only [show X = (T : ℚ) + 2 from rfl]
  have hfEq : f = 1 - 1 / X := by
    dsimp only [f]
    rw [one_sub_div hX.ne']
    have hNum : X - 1 = (T : ℚ) + 1 := by dsimp only [X]; ring
    rw [hNum]
  have hSeed : seedRatio 414 78 ≤ 1 + η := by decide +kernel
  have hSeedBudget : seedRatio 414 78 * f < 1 - 4 / Y := calc
    _ ≤ (1 + η) * f := mul_le_mul_of_nonneg_right hSeed hfNonneg
    _ = f + η * f := by ring
    _ ≤ f + η := add_le_add le_rfl
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hfLe hη)
    _ < _ := by rw [hfEq]; linarith only [hLossIdentity,hMargin]
  have hRatio : (A : ℚ) / N ≤ 2 * f := by
    simpa only [T,X,f,mul_div_assoc] using (ratio_lt_of_floor hN hGap).le
  have hW : 0 ≤ W L := by unfold W; positivity
  have hWCap : W L ^ 4 ≤ 1 / (1 - 4 / Y) :=
    W_pow_le (k := 4) (show 0 < L by omega) hLoss
  calc
    _ ≤ (seedRatio 414 78 * (2 * f)) * (1 / (1 - 4 / Y)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRatio (seedRatio_nonneg 414 78)) hWCap
        (pow_nonneg hW _) (mul_nonneg (seedRatio_nonneg 414 78) (by positivity))
    _ = (2 * (seedRatio 414 78 * f)) / (1 - 4 / Y) := by ring
    _ < 2 := (div_lt_iff₀ (sub_pos.mpr hLoss)).mpr (by linarith only [hSeedBudget])

/-- The least of four remaining prime factors lies below the extended count cutoff. -/
theorem minimum_lt_four_count_cutoff_of_threshold {m e x : ℕ} {R : ℕ × ℕ} {P D : Finset ℕ}
    (hP : ∀ y ∈ P, y.Prime ∧ y ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ y ∈ P, (y + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ y ∈ P, y)
    (hm : 414 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P)
    (hk : (P \ D).card = 4)
    (hx : x ∈ P \ D) (hxMin : ∀ y ∈ P \ D, x ≤ y)
    (hDen : 0 < R.2) (hW : (∏ y ∈ D, W y) = (R.1 : ℚ) / R.2)
    (hThreshold : lowerThreshold R ≤ 5 * 10 ^ 30) :
    x < remainingCountCutoff 4 R := by
  have hGap := raw_products_lt_two_of_balance hP E hD hDen hW
  have hThreshold' : lowerThreshold (R.1,R.2) ≤ 7 * 10 ^ 37 :=
    hThreshold.trans (by decide +kernel)
  obtain ⟨hL,hCap⟩ := four_prime_count_cap hDen hGap hThreshold'
  exact cutoff_of_count_abundance hP E hD hk ⟨hx,hxMin⟩ hL hm he hW hCap

#print axioms four_prime_count_cap
#print axioms minimum_lt_four_count_cutoff_of_threshold

end OMA.Erdos1052Z11NearExactTwelveFourCount
