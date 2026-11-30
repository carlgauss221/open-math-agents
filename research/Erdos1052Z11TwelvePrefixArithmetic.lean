import Erdos1052Z11TenPrefixArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelvePrefixArithmetic

open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open private seedNum seedDen weight_ratio from Erdos1052Z11FifthPrefixGapSieve
open private high_of_threshold from Erdos1052Z11SevenPrefixGapSieve
open private ratio_lt_two_iff seeded_lt_two_iff seed_weight_le from Erdos1052Z11TenPrefixArithmetic
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private W weight_one from Erdos1052Z11Without240283

set_option exponentiation.threshold 512

/-- Two integer comparisons for the last three primes of an exact-twelve prefix. -/
def twelvePrefixChecks (R : ℕ × ℕ) (y : ℕ) : Prop :=
  let L : ℕ := 52 * 10 ^ 28
  let K : ℕ := 5 * 10 ^ 59
  let k := max (y + 1) (R.1 / (2 * R.2 - R.1) + 1)
  seedNum * R.1 * (L + 1) ^ 3 < 2 * seedDen * R.2 * L ^ 3 ∧
    seedNum * R.1 * (k + 1) * (K + 1) ^ 2 < 2 * seedDen * R.2 * k * K ^ 2

instance (R : ℕ × ℕ) (y : ℕ) : Decidable (twelvePrefixChecks R y) := by
  unfold twelvePrefixChecks
  infer_instance

private theorem seeded_three_lt_two_of_cross {R : ℕ × ℕ} {x z Z : ℕ}
    (hB : 0 < R.2) (hx : 0 < x) (hz : 0 < z) (hZ : 0 < Z)
    (hCross : seedNum * R.1 * ((x + 1) * (z + 1) * (Z + 1)) <
      2 * seedDen * R.2 * (x * z * Z)) :
    seedRatio 382 78 * ((R.1 : ℚ) / R.2) * W x * W z * W Z < 2 := by
  have hDen := Nat.mul_pos (Nat.mul_pos hx hz) hZ
  have hCap := (seeded_lt_two_iff hB hDen).mpr hCross
  calc
    _ = seedRatio 382 78 * ((R.1 : ℚ) / R.2) * (W x * W z * W Z) := by ac_rfl
    _ < 2 := by
      rw [weight_ratio hx, weight_ratio hz, weight_ratio hZ, div_mul_div_comm, div_mul_div_comm]
      simpa only [Nat.cast_mul] using hCap

private theorem seeded_three_weights_le {A B a b c x z Z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hax : a ≤ x) (hbz : b ≤ z) (hcZ : c ≤ Z) :
    seedRatio 382 78 * ((A : ℚ) / B) * W x * W z * W Z ≤
      seedRatio 382 78 * ((A : ℚ) / B) * W a * W b * W c := by
  have hPrefix : 0 ≤ seedRatio 382 78 * ((A : ℚ) / B) :=
    mul_nonneg (seedRatio_nonneg _ _) (by positivity)
  have hW (p : ℕ) : 0 ≤ W p := zero_le_one.trans (weight_one p)
  exact mul_le_mul (seed_weight_le ha hb hax hbz) (weight_antitone_of_pos hc hcZ) (hW Z)
    (mul_nonneg (mul_nonneg hPrefix (hW a)) (hW b))

/-- The first comparison gives a uniform upper bound on the tenth prime. -/
theorem tenth_lt_of_twelve_prefix_checks {R : ℕ × ℕ} {y x z Z : ℕ} (hB : 0 < R.2)
    (hxz : x ≤ z) (hzZ : z ≤ Z)
    (hUpper : 2 ≤ seedRatio 382 78 * ((R.1 : ℚ) / R.2) * W x * W z * W Z)
    (hChecks : twelvePrefixChecks R y) : x < 52 * 10 ^ 28 := by
  let L : ℕ := 52 * 10 ^ 28
  have hL : 0 < L := by decide
  by_contra! hLarge
  have hCross : seedNum * R.1 * ((L + 1) * (L + 1) * (L + 1)) <
      2 * seedDen * R.2 * (L * L * L) := by
    simpa only [pow_three'] using (show seedNum * R.1 * (L + 1) ^ 3 <
      2 * seedDen * R.2 * L ^ 3 from hChecks.1)
  have hCap := seeded_three_lt_two_of_cross hB hL hL hL hCross
  exact (not_lt_of_ge hUpper)
    ((seeded_three_weights_le hL hL hL hLarge (hLarge.trans hxz) (hLarge.trans (hxz.trans hzZ))).trans_lt hCap)

/-- The second comparison bounds the eleventh prime using the raw threshold for the tenth. -/
theorem eleventh_lt_of_twelve_prefix_checks {R : ℕ × ℕ} {y x z Z : ℕ} (hB : 0 < R.2)
    (hyx : y < x) (hzZ : z ≤ Z) (hRaw10 : ((R.1 : ℚ) / R.2) * W x < 2)
    (hUpper : 2 ≤ seedRatio 382 78 * ((R.1 : ℚ) / R.2) * W x * W z * W Z)
    (hChecks : twelvePrefixChecks R y) : z < 5 * 10 ^ 59 := by
  let K : ℕ := 5 * 10 ^ 59
  let k := max (y + 1) (R.1 / (2 * R.2 - R.1) + 1)
  have hK : 0 < K := by decide
  have hk : 0 < k := (Nat.succ_pos y).trans_le (le_max_left _ _)
  have hx : 0 < x := (Nat.zero_le y).trans_lt hyx
  have hRawLe : (R.1 : ℚ) / R.2 ≤ ((R.1 : ℚ) / R.2) * W x := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (weight_one x)
      (by positivity : 0 ≤ (R.1 : ℚ) / R.2)
  have hAB := (ratio_lt_two_iff hB).mp (hRawLe.trans_lt hRaw10)
  have hkx : k ≤ x := by
    apply max_le (Nat.succ_le_of_lt hyx)
    by_contra! hSmall
    have hCross := high_of_threshold hAB (show x ≤ R.1 / (2 * R.2 - R.1) by omega)
    have hDen : (0 : ℚ) < (R.2 : ℚ) * x := by exact_mod_cast Nat.mul_pos hB hx
    apply (not_lt_of_ge ?_) hRaw10
    rw [weight_ratio hx, div_mul_div_comm, le_div_iff₀ hDen]
    exact_mod_cast hCross
  by_contra! hLarge
  have hCross : seedNum * R.1 * ((k + 1) * (K + 1) * (K + 1)) <
      2 * seedDen * R.2 * (k * K * K) := by
    simpa only [pow_two, mul_assoc] using (show seedNum * R.1 * (k + 1) * (K + 1) ^ 2 <
      2 * seedDen * R.2 * k * K ^ 2 from hChecks.2)
  have hCap := seeded_three_lt_two_of_cross hB hk hK hK hCross
  exact (not_lt_of_ge hUpper)
    ((seeded_three_weights_le hk hK hK hkx hLarge (hLarge.trans hzZ)).trans_lt hCap)

/-- Combine both bounds for the tail of twelve exterior primes. -/
theorem tail_lt_of_twelve_prefix_checks {R : ℕ × ℕ} {y x z Z : ℕ} (hB : 0 < R.2)
    (hyx : y < x) (hxz : x ≤ z) (hzZ : z ≤ Z) (hRaw10 : ((R.1 : ℚ) / R.2) * W x < 2)
    (hUpper : 2 ≤ seedRatio 382 78 * ((R.1 : ℚ) / R.2) * W x * W z * W Z)
    (hChecks : twelvePrefixChecks R y) : x < 52 * 10 ^ 28 ∧ z < 5 * 10 ^ 59 :=
  ⟨tenth_lt_of_twelve_prefix_checks hB hxz hzZ hUpper hChecks,
    eleventh_lt_of_twelve_prefix_checks hB hyx hzZ hRaw10 hUpper hChecks⟩

end OMA.Erdos1052Z11TwelvePrefixArithmetic
