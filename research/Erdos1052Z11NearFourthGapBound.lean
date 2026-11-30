import Erdos1052Z11TenPrefixRanges
import Erdos1052Z11ExteriorSeedBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourthGapBound

open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open private B from Erdos1052Z11Without240283

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

private theorem ratio_lt_of_floor {A N : ℕ} (hN : 0 < N) (hGap : A < 2 * N) :
    let T := lowerThreshold (A, N)
    (A : ℚ) / N < 2 * ((T : ℚ) + 1) / ((T : ℚ) + 2) := by
  let T := lowerThreshold (A, N)
  change (A : ℚ) / N < 2 * ((T : ℚ) + 1) / ((T : ℚ) + 2)
  have hStrict : A < (T + 1) * (2 * N - A) :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hGap)).mp (Nat.lt_succ_self T)
  have hCast : (A : ℚ) < (((T + 1) * (2 * N - A) : ℕ) : ℚ) := by exact_mod_cast hStrict
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub hGap.le] at hCast
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  rw [div_lt_div_iff₀ hN' (by positivity)]
  nlinarith only [hCast]

private theorem B_pow22_le {L : ℕ} (hL : 46 ≤ L) :
    B L ^ 22 ≤ 1 / (1 - 44 / ((L : ℚ) + 1)) := by
  have hL' : (46 : ℚ) ≤ L := by exact_mod_cast hL
  have hPos : (0 : ℚ) < (L : ℚ) + 1 := by positivity
  have hBPos : 0 < B L := by
    unfold B
    exact div_pos hPos (by linarith)
  have hRecip : (B L)⁻¹ = 1 + -(2 / ((L : ℚ) + 1)) := by
    rw [B, inv_div, ← sub_eq_add_neg, one_sub_div hPos.ne']
    ring
  have hArg : (-2 : ℚ) ≤ -(2 / ((L : ℚ) + 1)) := by
    apply neg_le_neg
    apply (div_le_iff₀ hPos).mpr
    linarith
  have hBern := one_add_mul_le_pow hArg 22
  have hLinear : 1 + (22 : ℚ) * -(2 / ((L : ℚ) + 1)) = 1 - 44 / ((L : ℚ) + 1) := by
    ring
  have hRecipPow : 1 - 44 / ((L : ℚ) + 1) ≤ (B L ^ 22)⁻¹ := by
    rw [← inv_pow, hRecip, ← hLinear]
    exact hBern
  have hDen : 0 < 1 - 44 / ((L : ℚ) + 1) := by
    apply sub_pos.mpr
    apply (div_lt_one hPos).mpr
    linarith
  apply (le_div_iff₀ hDen).mpr
  have h := mul_le_mul_of_nonneg_left hRecipPow (pow_nonneg hBPos.le 22)
  simpa only [mul_inv_cancel₀ (pow_ne_zero _ hBPos.ne')] using h

/-- An interval for the raw abundance floor gives a strict fourth-minimum cutoff. -/
theorem near_fourth_gap_bound {A N : ℕ} (hN : 0 < N) (hGap : A < 2 * N)
    (hLo : 4 * 10 ^ 19 ≤ lowerThreshold (A, N))
    (hHi : lowerThreshold (A, N) ≤ 125 * 10 ^ 22) :
    let L := 72 * lowerThreshold (A, N) + 1
    3 ≤ L ∧ 1149339649797187947662 ≤ L ∧ L < 94 * 10 ^ 24 ∧
      seedRatio 414 78 * ((A : ℚ) / N) *
        (B L ^ 18 * (B L ^ 4 * (1 / (1 - (1 : ℚ) / (4 * 10 ^ 24))))) < 2 := by
  let T := lowerThreshold (A, N)
  let L := 72 * T + 1
  let x : ℚ := 44 / ((L : ℚ) + 1)
  let δ : ℚ := 1 / (4 * 10 ^ 24)
  let η : ℚ := 1 / (10 ^ 30)
  let f : ℚ := ((T : ℚ) + 1) / ((T : ℚ) + 2)
  change 40000000000000000000 ≤ T at hLo
  change T ≤ 1250000000000000000000000 at hHi
  change 3 ≤ L ∧ 1149339649797187947662 ≤ L ∧ L < 94000000000000000000000000 ∧
    seedRatio 414 78 * ((A : ℚ) / N) * (B L ^ 18 * (B L ^ 4 * (1 / (1 - δ)))) < 2
  have hL : 46 ≤ L := by dsimp only [L]; omega
  have hFloor : 1149339649797187947662 ≤ L := by dsimp only [L]; omega
  have hUpper : L < 94000000000000000000000000 := by dsimp only [L]; omega
  refine ⟨by omega, hFloor, hUpper, ?_⟩
  have hTLo' : (40000000000000000000 : ℚ) ≤ T := by exact_mod_cast hLo
  have hTHi' : (T : ℚ) ≤ 125 * 10 ^ 22 := by
    exact_mod_cast hHi
  have hTPos : (0 : ℚ) < T := by linarith
  have hL' : (L : ℚ) = 72 * (T : ℚ) + 1 := by
    simp only [L, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hxNonneg : 0 ≤ x := by dsimp only [x]; positivity
  have hδNonneg : 0 ≤ δ := by norm_num [δ]
  have hηNonneg : 0 ≤ η := by norm_num [η]
  have hXLt : 0 < 1 - x := by
    apply sub_pos.mpr
    dsimp only [x]
    apply (div_lt_one (by positivity)).mpr
    linarith
  have hδLt : 0 < 1 - δ := by norm_num [δ]
  have hFactorCost : x * (T : ℚ) ≤ (11 : ℚ) / 18 := by
    dsimp only [x]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), hL']
    linarith
  have hConstantCost : (δ + η) * (T : ℚ) ≤ (δ + η) * (125 * 10 ^ 22) :=
    mul_le_mul_of_nonneg_left hTHi' (add_nonneg hδNonneg hηNonneg)
  have hUniform : (11 : ℚ) / 18 + (δ + η) * (125 * 10 ^ 22) < 15 / 16 := by
    norm_num [δ, η]
  have hScaled : (x + δ + η) * (T : ℚ) < (15 : ℚ) / 16 := by
    calc
      _ = x * (T : ℚ) + (δ + η) * (T : ℚ) := by ring
      _ ≤ _ := add_le_add hFactorCost hConstantCost
      _ < _ := hUniform
  have hBudget : x + δ + η < 1 / ((T : ℚ) + 2) := by
    calc
      _ < ((15 : ℚ) / 16) / (T : ℚ) := (lt_div_iff₀ hTPos).mpr hScaled
      _ < _ := by
        rw [div_lt_div_iff₀ hTPos (by positivity)]
        linarith
  have hfNonneg : 0 ≤ f := by dsimp only [f]; positivity
  have hfLe : f ≤ 1 := by
    dsimp only [f]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hfEq : f = 1 - 1 / ((T : ℚ) + 2) := by
    dsimp only [f]
    rw [one_sub_div (by positivity)]
    ring
  have hSeed : seedRatio 414 78 ≤ 1 + η := by decide +kernel
  have hSeedBudget : seedRatio 414 78 * f < (1 - x) * (1 - δ) := by
    calc
      _ ≤ (1 + η) * f := mul_le_mul_of_nonneg_right hSeed hfNonneg
      _ = f + η * f := by ring
      _ ≤ f + η := by
        have h := mul_le_mul_of_nonneg_left hfLe hηNonneg
        linarith only [h]
      _ = 1 - 1 / ((T : ℚ) + 2) + η := by rw [hfEq]
      _ < 1 - x - δ := by linarith only [hBudget]
      _ ≤ _ := by nlinarith only [mul_nonneg hxNonneg hδNonneg]
  have hRatio : (A : ℚ) / N ≤ 2 * f := by
    have h := (ratio_lt_of_floor hN hGap).le
    simpa only [T, f, mul_div_assoc] using h
  have hB : 0 ≤ B L := by
    have hLnum : (46 : ℚ) ≤ L := by exact_mod_cast hL
    unfold B
    exact div_nonneg (by positivity) (by linarith)
  rw [← mul_assoc (B L ^ 18), ← pow_add]
  change seedRatio 414 78 * ((A : ℚ) / N) * (B L ^ 22 * (1 / (1 - δ))) < 2
  have hLeft := mul_le_mul_of_nonneg_left hRatio (seedRatio_nonneg 414 78)
  have hPureNonneg : 0 ≤ 1 / (1 - δ) := div_nonneg zero_le_one hδLt.le
  have hRight := mul_le_mul_of_nonneg_right (B_pow22_le hL) hPureNonneg
  calc
    _ ≤ (seedRatio 414 78 * (2 * f)) * ((1 / (1 - x)) * (1 / (1 - δ))) :=
      mul_le_mul hLeft hRight (mul_nonneg (pow_nonneg hB _) hPureNonneg)
        (mul_nonneg (seedRatio_nonneg 414 78) (mul_nonneg (by norm_num) hfNonneg))
    _ = (2 * (seedRatio 414 78 * f)) * ((1 / (1 - x)) * (1 / (1 - δ))) := by ring
    _ < _ := by
      rw [div_mul_div_comm, one_mul, ← mul_div_assoc, mul_one, div_lt_iff₀ (mul_pos hXLt hδLt)]
      linarith only [hSeedBudget]

end OMA.Erdos1052Z11NearFourthGapBound
