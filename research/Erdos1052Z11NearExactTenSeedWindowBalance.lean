import Erdos1052Z11NearFourBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeedWindowBalance

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedBounds
  (abundance_eq_of_balance seedRatio seedRatio_nonneg)
open OMA.Erdos1052Z11FiniteTailWeightBounds (seeded_prefix_tail_ge_two_of_floors)
open OMA.Erdos1052Z11NearFourBounds (threshold_lt_of_balance)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private weight_ratio from Erdos1052Z11FifthPrefixGapSieve
open private seed_414_78_eq from Erdos1052Z11NearFourBounds

set_option exponentiation.threshold 512
set_option maxHeartbeats 2000000

private def seedFactorNum : ℕ :=
  (2 ^ 414 + 1) * (11 ^ 78 + 1) * (10 ^ 41 + 1) * (10 ^ 39 + 1)

private def seedFactorDen : ℕ :=
  2 ^ 414 * 11 ^ 78 * 10 ^ 41 * 10 ^ 39

/-- Numerator of the prefix weight after applying both seed-prime bounds. -/
def seedWindowNum (A : ℕ) : ℕ := A * seedFactorNum

/-- Denominator for the resulting comparison with abundance two. -/
def seedWindowDen (N : ℕ) : ℕ := 2 * N * seedFactorDen

/-- Upper endpoint for the only moderate exterior prime left. -/
def seedWindowUpper (R : ℕ × ℕ) : ℕ :=
  seedWindowNum R.1 / (seedWindowDen R.2 - seedWindowNum R.1)

private theorem cross_mul_weight_cap {R : ℕ × ℕ} {v k : ℕ}
    (hDen : 0 < R.2) (hv : 0 < v)
    (hUpper : 2 ≤ seedRatio 414 78 * W (10 ^ 41) * W (10 ^ 39) *
      ((R.1 : ℚ) / R.2) * W v ^ k) :
    seedWindowDen R.2 * v ^ k ≤ seedWindowNum R.1 * (v + 1) ^ k := by
  rw [seed_414_78_eq, weight_ratio (by decide : 0 < (10 : ℕ) ^ 41),
    weight_ratio (by decide : 0 < (10 : ℕ) ^ 39), weight_ratio hv, div_pow] at hUpper
  let N := seedFactorDen * R.2 * v ^ k
  let A := seedFactorNum * R.1 * (v + 1) ^ k
  have hRatio : (2 : ℚ) ≤ (A : ℚ) / N := by
    simpa only [A, N, seedFactorNum, seedFactorDen, Nat.cast_mul, Nat.cast_pow,
      div_mul_div_comm, mul_assoc] using hUpper
  have hN : 0 < N := by unfold N seedFactorDen; positivity
  have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
  have hCross : 2 * N ≤ A := by exact_mod_cast (le_div_iff₀ hNQ).mp hRatio
  unfold seedWindowNum seedWindowDen
  dsimp only [N, A] at hCross
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hCross

/-- Once two exterior primes have the seed-prime floors, any common floor for
at most k other exterior primes satisfies the corresponding integer abundance test. -/
theorem seed_window_feasible_of_balance {m e v x y k : ℕ} {P D : Finset ℕ}
    {R : ℕ × ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 414 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P)
    (hx : x ∈ P \ D) (hy : y ∈ P \ insert x D)
    (hxFloor : 10 ^ 41 ≤ x) (hyFloor : 10 ^ 39 ≤ y)
    (hk : (P \ insert y (insert x D)).card ≤ k)
    (hMin : ∀ q ∈ P \ insert y (insert x D), v ≤ q) (hv : 0 < v)
    (hDen : 0 < R.2) (hW : (∏ p ∈ D, W p) = (R.1 : ℚ) / R.2) :
    seedWindowDen R.2 * v ^ k ≤ seedWindowNum R.1 * (v + 1) ^ k := by
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyP, hyOut⟩ := Finset.mem_sdiff.mp hy
  have hDxy : insert y (insert x D) ⊆ P :=
    Finset.insert_subset hyP (Finset.insert_subset hxP hD)
  have hUpper := seeded_prefix_tail_ge_two_of_floors hm he hDxy rfl hMin hv
    (abundance_eq_of_balance hP E)
  rw [Finset.prod_insert hyOut, Finset.prod_insert hxOut, hW] at hUpper
  have hWeightNonneg (a : ℕ) : 0 ≤ W a := zero_le_one.trans (weight_one a)
  have hPrefixNonneg : 0 ≤ (R.1 : ℚ) / R.2 := by positivity
  have hxLe := weight_antitone_of_pos (by decide : 0 < (10 : ℕ) ^ 41) hxFloor
  have hyLe := weight_antitone_of_pos (by decide : 0 < (10 : ℕ) ^ 39) hyFloor
  have hPrefixLe : W y * (W x * ((R.1 : ℚ) / R.2)) ≤
      W (10 ^ 39) * (W (10 ^ 41) * ((R.1 : ℚ) / R.2)) :=
    mul_le_mul hyLe (mul_le_mul_of_nonneg_right hxLe hPrefixNonneg)
      (mul_nonneg (hWeightNonneg x) hPrefixNonneg) (hWeightNonneg _)
  have hCapNonneg : 0 ≤ W (10 ^ 39) * (W (10 ^ 41) * ((R.1 : ℚ) / R.2)) :=
    mul_nonneg (hWeightNonneg _) (mul_nonneg (hWeightNonneg _) hPrefixNonneg)
  have hScaled := hUpper.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hPrefixLe (seedRatio_nonneg _ _))
    (pow_le_pow_right₀ (weight_one v) hk)
    (pow_nonneg (hWeightNonneg v) _) (mul_nonneg (seedRatio_nonneg _ _) hCapNonneg))
  apply cross_mul_weight_cap hDen hv
  calc
    2 ≤ seedRatio 414 78 * (W (10 ^ 39) * (W (10 ^ 41) * ((R.1 : ℚ) / R.2))) * W v ^ k := hScaled
    _ = _ := by ac_rfl

/-- If just one moderate prime remains, its weight must lie in the stated
integer window. -/
theorem seventh_seed_window_of_balance {m e v x y : ℕ} {P D : Finset ℕ}
    {R : ℕ × ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 414 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P)
    (hTail : P \ D = {v, x, y}) (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
    (hxFloor : 10 ^ 41 ≤ x) (hyFloor : 10 ^ 39 ≤ y)
    (hDen : 0 < R.2) (hW : (∏ p ∈ D, W p) = (R.1 : ℚ) / R.2)
    (hNumLt : seedWindowNum R.1 < seedWindowDen R.2) :
    lowerThreshold R < v ∧ v ≤ seedWindowUpper R := by
  have hx : x ∈ P \ D := by rw [hTail]; simp
  have hyBase : y ∈ P \ D := by rw [hTail]; simp
  obtain ⟨hyP, hyD⟩ := Finset.mem_sdiff.mp hyBase
  have hy : y ∈ P \ insert x D :=
    Finset.mem_sdiff.mpr ⟨hyP, fun h => (Finset.mem_insert.mp h).elim hxy.symm hyD⟩
  have hv : v ∈ P \ D := by rw [hTail]; simp
  have hvPos := (hP v (Finset.mem_sdiff.mp hv).1).1.pos
  have hRemain : P \ insert y (insert x D) = {v} := by
    rw [Finset.sdiff_insert, Finset.sdiff_insert, hTail]
    ext q
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hk : (P \ insert y (insert x D)).card = 1 := by rw [hRemain, Finset.card_singleton]
  have hMin : ∀ q ∈ P \ insert y (insert x D), v ≤ q := by
    rw [hRemain]
    intro q hq
    rw [Finset.mem_singleton.mp hq]
  have hCross := seed_window_feasible_of_balance hP E hm he hD hx hy hxFloor hyFloor
    hk.le hMin hvPos hDen hW
  rw [pow_one, pow_one, Nat.mul_add, Nat.mul_one] at hCross
  refine ⟨threshold_lt_of_balance hD hv hvPos hDen hW (abundance_eq_of_balance hP E), ?_⟩
  unfold seedWindowUpper
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hNumLt)).mpr
  have hSplit : (seedWindowDen R.2 - seedWindowNum R.1) * v + seedWindowNum R.1 * v =
      seedWindowDen R.2 * v := by rw [← Nat.add_mul, Nat.sub_add_cancel hNumLt.le]
  rw [Nat.mul_comm v]
  omega

/-- The maximal raw threshold implies a uniform bound for the seeded endpoint. -/
theorem seed_window_upper_lt_of_threshold {R : ℕ × ℕ} (hRaw : R.1 < 2 * R.2)
    (hThreshold : lowerThreshold R ≤ 17 * 10 ^ 28) :
    seedWindowNum R.1 < seedWindowDen R.2 ∧
      seedWindowUpper R < 17 * 10 ^ 28 + 3 * 10 ^ 19 := by
  let B : ℕ := 17 * 10 ^ 28 + 1
  let L : ℕ := 17 * 10 ^ 28 + 3 * 10 ^ 19
  have hFloor : lowerThreshold R < B := Nat.lt_succ_of_le hThreshold
  have hRawCross : R.1 < B * (2 * R.2 - R.1) :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hRaw)).mp hFloor
  have hScale : (B + 1) * R.1 ≤ B * (2 * R.2) := by
    have hSplit : B * (2 * R.2 - R.1) + B * R.1 = B * (2 * R.2) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hRaw.le]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hCheck : (L + 1) * seedFactorNum * B < L * seedFactorDen * (B + 1) := by
    dsimp only [L, B]
    decide +kernel
  have hDenPos : 0 < 2 * R.2 := by omega
  have hScaled : (B + 1) * ((L + 1) * seedWindowNum R.1) < (B + 1) * (L * seedWindowDen R.2) := calc
    _ = ((L + 1) * seedFactorNum) * ((B + 1) * R.1) := by unfold seedWindowNum; ac_rfl
    _ ≤ ((L + 1) * seedFactorNum) * (B * (2 * R.2)) := Nat.mul_le_mul_left _ hScale
    _ = ((L + 1) * seedFactorNum * B) * (2 * R.2) := by ac_rfl
    _ < (L * seedFactorDen * (B + 1)) * (2 * R.2) := Nat.mul_lt_mul_of_pos_right hCheck hDenPos
    _ = _ := by unfold seedWindowDen; ac_rfl
  have hCross := Nat.lt_of_mul_lt_mul_left hScaled
  have hNumLt : seedWindowNum R.1 < seedWindowDen R.2 := by
    by_contra! hGe
    exact (not_le_of_gt hCross) ((Nat.mul_le_mul_left L hGe).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ L)))
  refine ⟨hNumLt, (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hNumLt)).mpr ?_⟩
  have hSplit : L * (seedWindowDen R.2 - seedWindowNum R.1) + L * seedWindowNum R.1 =
      L * seedWindowDen R.2 := by rw [← Nat.mul_add, Nat.sub_add_cancel hNumLt.le]
  rw [Nat.add_mul, Nat.one_mul] at hCross
  omega

end OMA.Erdos1052Z11NearExactTenSeedWindowBalance
