import Erdos1052Z11TenPrefixProducts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TenPrefixArithmetic

open OMA.Erdos1052Z11TenPrefixProducts (tenPrefixFeasible tenPrefixChecks)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open private seedNum seedDen weight_ratio from Erdos1052Z11FifthPrefixGapSieve
open private high_of_threshold from Erdos1052Z11SevenPrefixGapSieve
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private W weight_one from Erdos1052Z11Without240283

set_option exponentiation.threshold 512

private theorem seed_ratio_eq : seedRatio 382 78 = (seedNum : ℚ) / seedDen := by
  decide +kernel

private theorem ratio_lt_two_iff {A B : ℕ} (hB : 0 < B) :
    (A : ℚ) / B < 2 ↔ A < 2 * B := by
  have hBQ : (0 : ℚ) < B := by exact_mod_cast hB
  rw [div_lt_iff₀ hBQ]
  norm_cast

private theorem seeded_lt_two_iff {A B N D : ℕ} (hB : 0 < B) (hD : 0 < D) :
    seedRatio 382 78 * ((A : ℚ) / B) * ((N : ℚ) / D) < 2 ↔
      seedNum * A * N < 2 * seedDen * B * D := by
  have hSeedDen : (0 : ℚ) < seedDen := by decide
  have hBQ : (0 : ℚ) < B := by exact_mod_cast hB
  have hDQ : (0 : ℚ) < D := by exact_mod_cast hD
  rw [seed_ratio_eq, div_mul_div_comm, div_mul_div_comm,
    div_lt_iff₀ (mul_pos (mul_pos hSeedDen hBQ) hDQ)]
  simp only [← mul_assoc]
  norm_cast

private theorem seed_weight_le {A B a b c d : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hab : a ≤ b) (hcd : c ≤ d) :
    seedRatio 382 78 * ((A : ℚ) / B) * W b * W d ≤
      seedRatio 382 78 * ((A : ℚ) / B) * W a * W c := by
  have hPrefix : 0 ≤ seedRatio 382 78 * ((A : ℚ) / B) :=
    mul_nonneg (seedRatio_nonneg _ _) (by positivity)
  rw [mul_assoc (seedRatio 382 78 * ((A : ℚ) / B)),
    mul_assoc (seedRatio 382 78 * ((A : ℚ) / B))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (weight_antitone_of_pos ha hab) (weight_antitone_of_pos hc hcd)
      (zero_le_one.trans (weight_one d)) (zero_le_one.trans (weight_one a))) hPrefix

/-- Integer feasibility follows from the raw and seeded rational bounds. -/
theorem ten_prefix_feasible_of_ratios {R : ℕ × ℕ} {x k : ℕ} (hB : 0 < R.2) (hx : 0 < x)
    (hRaw : (R.1 : ℚ) / R.2 < 2)
    (hUpper : 2 ≤ seedRatio 382 78 * ((R.1 : ℚ) / R.2) * W x ^ k) :
    tenPrefixFeasible R x k := by
  refine ⟨(ratio_lt_two_iff hB).mp hRaw, ?_⟩
  apply le_of_not_gt
  intro hLt
  have hCap := (seeded_lt_two_iff hB (pow_pos hx k)).mpr hLt
  apply (not_lt_of_ge hUpper)
  rw [weight_ratio hx, div_pow]
  simpa only [Nat.cast_pow] using hCap

/-- The first prefix certificate bounds the smaller of the last two primes. -/
theorem ninth_lt_of_ten_prefix_checks {R : ℕ × ℕ} {y z : ℕ} (hB : 0 < R.2) (hy : 0 < y)
    (hyz : y ≤ z) (hUpper : 2 ≤ seedRatio 382 78 * ((R.1 : ℚ) / R.2) * W y * W z)
    (hChecks : tenPrefixChecks R) : y < 50000000000000000000000000000 := by
  let L : ℕ := 50000000000000000000000000000
  have hL : 0 < L := by decide
  by_contra! hLarge
  have hDen := mul_pos hL hL
  have hInt : seedNum * R.1 * ((L + 1) * (L + 1)) < 2 * seedDen * R.2 * (L * L) := by
    simpa only [pow_two] using (show seedNum * R.1 * (L + 1) ^ 2 <
      2 * seedDen * R.2 * L ^ 2 from hChecks.1)
  have hCap : seedRatio 382 78 * ((R.1 : ℚ) / R.2) * W L * W L < 2 := by
    rw [mul_assoc, weight_ratio hL, div_mul_div_comm]
    simpa only [Nat.cast_mul] using (seeded_lt_two_iff hB hDen).mpr hInt
  have hLe := seed_weight_le (A := R.1) (B := R.2) hy hy (le_refl y) hyz
  exact (not_lt_of_ge hUpper) (hLe.trans_lt ((seed_weight_le hL hL hLarge hLarge).trans_lt hCap))

/-- The second prefix certificate excludes a tenth prime at the stated cutoff. -/
theorem not_two_of_ten_prefix_checks {R : ℕ × ℕ} {y z : ℕ} (hB : 0 < R.2) (hy : 0 < y)
    (hRaw9 : ((R.1 : ℚ) / R.2) * W y < 2) (hZ : (10 : ℕ) ^ 70 ≤ z)
    (hUpper : 2 ≤ seedRatio 382 78 * ((R.1 : ℚ) / R.2) * W y * W z)
    (hChecks : tenPrefixChecks R) : False := by
  let k := R.1 / (2 * R.2 - R.1)
  let Z : ℕ := 10 ^ 70
  have hZPos : 0 < Z := by decide
  have hRawLe : (R.1 : ℚ) / R.2 ≤ ((R.1 : ℚ) / R.2) * W y := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (weight_one y)
      (by positivity : 0 ≤ (R.1 : ℚ) / R.2)
  have hAB := (ratio_lt_two_iff hB).mp (hRawLe.trans_lt hRaw9)
  have hyk : k + 1 ≤ y := by
    by_contra! hSmall
    have hCross := high_of_threshold hAB (show y ≤ k by omega)
    have hDen : (0 : ℚ) < (R.2 : ℚ) * y := by exact_mod_cast Nat.mul_pos hB hy
    apply (not_lt_of_ge ?_) hRaw9
    rw [weight_ratio hy, div_mul_div_comm, le_div_iff₀ hDen]
    exact_mod_cast hCross
  have hkPos : 0 < k + 1 := Nat.succ_pos k
  have hDen := mul_pos hkPos hZPos
  have hInt : seedNum * R.1 * ((k + 1 + 1) * (Z + 1)) <
      2 * seedDen * R.2 * ((k + 1) * Z) := by
    simpa only [Nat.add_assoc, mul_assoc] using (show seedNum * R.1 * (k + 2) * (Z + 1) <
      2 * seedDen * R.2 * (k + 1) * Z from hChecks.2)
  have hCap : seedRatio 382 78 * ((R.1 : ℚ) / R.2) * W (k + 1) * W Z < 2 := by
    rw [mul_assoc, weight_ratio hkPos, weight_ratio hZPos, div_mul_div_comm]
    simpa only [Nat.cast_mul] using (seeded_lt_two_iff hB hDen).mpr hInt
  exact (not_lt_of_ge hUpper) ((seed_weight_le hkPos hZPos hyk hZ).trans_lt hCap)

end OMA.Erdos1052Z11TenPrefixArithmetic
