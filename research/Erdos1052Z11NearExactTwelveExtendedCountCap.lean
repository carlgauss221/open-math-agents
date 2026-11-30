import Erdos1052Z11NearExactTenPrefixCuts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveExtendedCountCap

open scoped BigOperators
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenCountBalance (cutoff_of_count_abundance raw_products_lt_two_of_balance)
open private W from Erdos1052Z11Without240283
open private W_pow_le from Erdos1052Z11NearExactTenCountGap
open private ratio_lt_of_floor from Erdos1052Z11NearFourthGapBound

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

/-- A uniform cutoff from the remaining number of weights and the raw abundance floor. -/
theorem near_count_cap_through_10_pow_37 {A N k : ℕ}
    (hN : 0 < N) (hGap : A < 2 * N) (hT : lowerThreshold (A, N) ≤ 10 ^ 37)
    (hk : 0 < k) (hk10 : k ≤ 10) :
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
  have hK' : (k : ℚ) ≤ 10 := by exact_mod_cast hk10
  have hT' : (T : ℚ) ≤ 10 ^ 37 := by exact_mod_cast hT
  have hTUpper : (T : ℚ) + 2 ≤ (10 : ℚ) ^ 37 + 2 := add_le_add hT' le_rfl
  have hLUpper : (L : ℚ) + 1 ≤ 10 * ((10 : ℚ) ^ 37 + 2) + 2 := by
    rw [hLCast]
    exact add_le_add (mul_le_mul hK' hTUpper hTPos.le (by norm_num)) le_rfl
  have hDenUpper : ((T : ℚ) + 2) * ((L : ℚ) + 1) ≤
      ((10 : ℚ) ^ 37 + 2) * (10 * (10 ^ 37 + 2) + 2) :=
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

theorem minimum_lt_count_cutoff_through_10_pow_37 {m e k x : ℕ} {R : ℕ × ℕ} {P D : Finset ℕ}
    (hP : ∀ y ∈ P, y.Prime ∧ y ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ y ∈ P, (y + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ y ∈ P, y)
    (hm : 414 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P)
    (hk : (P \ D).card = k) (hkPos : 0 < k) (hkUpper : k ≤ 10)
    (hx : x ∈ P \ D) (hxMin : ∀ y ∈ P \ D, x ≤ y)
    (hDen : 0 < R.2) (hW : (∏ y ∈ D, W y) = (R.1 : ℚ) / R.2)
    (hThreshold : lowerThreshold R ≤ 10 ^ 37) :
    x < remainingCountCutoff k R := by
  have hGap := raw_products_lt_two_of_balance hP E hD hDen hW
  obtain ⟨hL, hCap⟩ := near_count_cap_through_10_pow_37 hDen hGap hThreshold hkPos hkUpper
  exact cutoff_of_count_abundance hP E hD hk ⟨hx, hxMin⟩ hL hm he hW hCap

#print axioms near_count_cap_through_10_pow_37
#print axioms minimum_lt_count_cutoff_through_10_pow_37

end OMA.Erdos1052Z11NearExactTwelveExtendedCountCap
