import Erdos1052Z11NearFourthGapBound
import Erdos1052Z11PureSuccessorTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFifthGapBound

open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta)
open private B from Erdos1052Z11Without240283
open private ratio_lt_of_floor from Erdos1052Z11NearFourthGapBound

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

private theorem B_pow_le {k L : ℕ} (hL : 2 ≤ L)
    (hLoss : 2 * (k : ℚ) / ((L : ℚ) + 1) < 1) :
    B L ^ k ≤ 1 / (1 - 2 * (k : ℚ) / ((L : ℚ) + 1)) := by
  have hL' : (2 : ℚ) ≤ L := by exact_mod_cast hL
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
  have hLinear : 1 + (k : ℚ) * -(2 / ((L : ℚ) + 1)) =
      1 - 2 * (k : ℚ) / ((L : ℚ) + 1) := by
    ring
  have hRecipPow : 1 - 2 * (k : ℚ) / ((L : ℚ) + 1) ≤ (B L ^ k)⁻¹ := by
    rw [← inv_pow, hRecip, ← hLinear]
    exact one_add_mul_le_pow hArg k
  apply (le_div_iff₀ (sub_pos.mpr hLoss)).mpr
  have h := mul_le_mul_of_nonneg_left hRecipPow (pow_nonneg hBPos.le k)
  simpa only [mul_inv_cancel₀ (pow_ne_zero _ hBPos.ne')] using h

private theorem seeded_product_lt_two_of_loss {A N L k : ℕ} {δ : ℚ}
    (hN : 0 < N) (hGap : A < 2 * N) (hL : 2 ≤ L) (hδ : 0 ≤ δ)
    (hLoss : 2 * (k : ℚ) / ((L : ℚ) + 1) + δ + 1 / (10 : ℚ) ^ 30 <
      1 / ((lowerThreshold (A, N) : ℚ) + 2)) :
    seedRatio 414 78 * ((A : ℚ) / N) * (B L ^ k * (1 / (1 - δ))) < 2 := by
  let T := lowerThreshold (A, N)
  let x : ℚ := 2 * (k : ℚ) / ((L : ℚ) + 1)
  let η : ℚ := 1 / (10 ^ 30)
  let f : ℚ := ((T : ℚ) + 1) / ((T : ℚ) + 2)
  change x + δ + η < 1 / ((T : ℚ) + 2) at hLoss
  have hxNonneg : 0 ≤ x := by dsimp only [x]; positivity
  have hηNonneg : 0 ≤ η := by norm_num [η]
  have hOne : 1 / ((T : ℚ) + 2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have hNonneg : (0 : ℚ) ≤ T := by positivity
    linarith
  have hxLt : x < 1 := by linarith
  have hδDen : 0 < 1 - δ := by linarith
  have hfNonneg : 0 ≤ f := by dsimp only [f]; positivity
  have hfLe : f ≤ 1 := by
    dsimp only [f]
    rw [div_le_iff₀ (by positivity)]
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
      _ < 1 - x - δ := by linarith only [hLoss]
      _ ≤ _ := by nlinarith only [mul_nonneg hxNonneg hδ]
  have hRatio : (A : ℚ) / N ≤ 2 * f := by
    have h := (ratio_lt_of_floor hN hGap).le
    simpa only [T, f, mul_div_assoc] using h
  have hB : 0 ≤ B L := by
    have hLnum : (2 : ℚ) ≤ L := by exact_mod_cast hL
    unfold B
    exact div_nonneg (by positivity) (by linarith)
  have hLeft := mul_le_mul_of_nonneg_left hRatio (seedRatio_nonneg 414 78)
  have hPureNonneg : 0 ≤ 1 / (1 - δ) := div_nonneg zero_le_one hδDen.le
  have hRight := mul_le_mul_of_nonneg_right (B_pow_le hL hxLt) hPureNonneg
  calc
    _ ≤ (seedRatio 414 78 * (2 * f)) * ((1 / (1 - x)) * (1 / (1 - δ))) :=
      mul_le_mul hLeft hRight (mul_nonneg (pow_nonneg hB _) hPureNonneg)
        (mul_nonneg (seedRatio_nonneg 414 78) (mul_nonneg (by norm_num) hfNonneg))
    _ = (2 * (seedRatio 414 78 * f)) * ((1 / (1 - x)) * (1 / (1 - δ))) := by ring
    _ < _ := by
      rw [div_mul_div_comm, one_mul, ← mul_div_assoc, mul_one,
        div_lt_iff₀ (mul_pos (sub_pos.mpr hxLt) hδDen)]
      linarith only [hSeedBudget]

/-- The abundance floor and the geometric tail give a strict fifth-minimum cutoff. -/
theorem near_fifth_gap_bound {A N : ℕ} (hN : 0 < N) (hGap : A < 2 * N)
    (hLo : 4 * 10 ^ 19 ≤ lowerThreshold (A, N))
    (hHi : lowerThreshold (A, N) ≤ 27 * 10 ^ 24) :
    let L := 80 * lowerThreshold (A, N) + 1
    3 ≤ L ∧ 1149339649797187947662 ≤ L ∧ L < 22 * 10 ^ 26 ∧
      seedRatio 414 78 * ((A : ℚ) / N) *
        (B L ^ 19 * (B L ^ 16 * (1 / (1 - tailDelta (10 ^ 29) 29)))) < 2 := by
  let T := lowerThreshold (A, N)
  let L := 80 * T + 1
  let x : ℚ := 70 / ((L : ℚ) + 1)
  let δ : ℚ := tailDelta (10 ^ 29) 29
  let η : ℚ := 1 / (10 ^ 30)
  change 40000000000000000000 ≤ T at hLo
  change T ≤ 27000000000000000000000000 at hHi
  change 3 ≤ L ∧ 1149339649797187947662 ≤ L ∧ L < 2200000000000000000000000000 ∧
    seedRatio 414 78 * ((A : ℚ) / N) * (B L ^ 19 * (B L ^ 16 * (1 / (1 - δ)))) < 2
  have hL : 3 ≤ L := by dsimp only [L]; omega
  have hFloor : 1149339649797187947662 ≤ L := by dsimp only [L]; omega
  have hUpper : L < 2200000000000000000000000000 := by dsimp only [L]; omega
  refine ⟨hL, hFloor, hUpper, ?_⟩
  have hTLo' : (40000000000000000000 : ℚ) ≤ T := by exact_mod_cast hLo
  have hTHi' : (T : ℚ) ≤ 27 * 10 ^ 24 := by exact_mod_cast hHi
  have hTPos : (0 : ℚ) < T := by linarith
  have hL' : (L : ℚ) = 80 * (T : ℚ) + 1 := by
    simp only [L, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hδNonneg : 0 ≤ δ := by decide +kernel
  have hδSmall : δ < 1 / (3 * 10 ^ 26) := by decide +kernel
  have hFactorCost : x * (T : ℚ) ≤ (7 : ℚ) / 8 := by
    dsimp only [x]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), hL']
    linarith
  have hConstantCost : (δ + η) * (T : ℚ) ≤ (1 / (3 * 10 ^ 26) + η) * (27 * 10 ^ 24) :=
    mul_le_mul (add_le_add hδSmall.le le_rfl) hTHi' hTPos.le (by positivity)
  have hUniform : (7 : ℚ) / 8 + (1 / (3 * 10 ^ 26) + η) * (27 * 10 ^ 24) < 31 / 32 := by
    norm_num [η]
  have hScaled : (x + δ + η) * (T : ℚ) < (31 : ℚ) / 32 := by
    calc
      _ = x * (T : ℚ) + (δ + η) * (T : ℚ) := by ring
      _ ≤ _ := add_le_add hFactorCost hConstantCost
      _ < _ := hUniform
  have hBudget : x + δ + η < 1 / ((T : ℚ) + 2) := by
    calc
      _ < ((31 : ℚ) / 32) / (T : ℚ) := (lt_div_iff₀ hTPos).mpr hScaled
      _ < _ := by
        rw [div_lt_div_iff₀ hTPos (by positivity)]
        linarith
  rw [← mul_assoc (B L ^ 19), ← pow_add]
  change seedRatio 414 78 * ((A : ℚ) / N) * (B L ^ 35 * (1 / (1 - δ))) < 2
  refine seeded_product_lt_two_of_loss hN hGap (by omega) hδNonneg ?_
  simpa only [Nat.cast_ofNat, show (2 : ℚ) * 35 = 70 by norm_num, x, η, T] using hBudget

end OMA.Erdos1052Z11NearFifthGapBound
