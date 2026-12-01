import Erdos1052Z11FarTenthRoundedWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTenthRoundedWindowAt

open OMA.Erdos1052Z11TwelveRoundedBounds (RoundValid roundScale roundLower)
open OMA.Erdos1052Z11FarTenthRoundedWindow (farTenthCap farTenthLower farTenthUpper)
open private low_lt_twice_scale raw_ge_of_le_round_lower from Erdos1052Z11TwelveRoundedBounds
open private raw_le_rounded_upper split_cross_product from Erdos1052Z11FarTenthRoundedWindow
open private weight_ratio from Erdos1052Z11FifthPrefixGapSieve
open private W from Erdos1052Z11Without240283

/-- Numerator of the correction when each of the eight large exteriors is at least `B`. -/
def farTenthTailNumAt (B : ℕ) : ℕ := (10 ^ 60 + 1) * (B + 1) ^ 8

/-- Denominator of the correction for the seeds and eight large exteriors. -/
def farTenthTailDenAt (B : ℕ) : ℕ := 10 ^ 60 * B ^ 8

/-- Inclusive upper endpoint at the chosen floor for the eight large exteriors. -/
def farTenthUpperAt (B : ℕ) (I : ℕ × ℕ) : ℕ :=
  let A := I.2 * farTenthTailNumAt B
  let C := 2 * roundScale * farTenthTailDenAt B
  if A < C then min (farTenthCap - 1) (A / (C - A)) else farTenthCap - 1

/-- At the original floor, the two definitions compute the same endpoint. -/
theorem far_tenth_upper_at_old_floor (I : ℕ × ℕ) :
    farTenthUpperAt (10 ^ 45) I = farTenthUpper I := rfl

/-- The correction is the product of the seed weight bound and
the eight large exterior weight bounds. -/
theorem far_tenth_tail_ratio_at_eq {B : ℕ} (hB : 0 < B) :
    (farTenthTailNumAt B : ℚ) / farTenthTailDenAt B = W (10 ^ 60) * W B ^ 8 := by
  have h60 : 0 < (10 : ℕ) ^ 60 := by decide
  simp only [weight_ratio h60, weight_ratio hB, div_pow, div_mul_div_comm,
    farTenthTailNumAt, farTenthTailDenAt, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]

/-- The upper endpoint admits an equivalent integer comparison. -/
theorem far_tenth_le_upper_at_iff {B : ℕ} {I : ℕ × ℕ} {x : ℕ} :
    x ≤ farTenthUpperAt B I ↔ x < farTenthCap ∧
      (2 * roundScale * farTenthTailDenAt B) * x ≤ (I.2 * farTenthTailNumAt B) * (x + 1) := by
  let A := I.2 * farTenthTailNumAt B
  let C := 2 * roundScale * farTenthTailDenAt B
  have hCap : 0 < farTenthCap := by unfold farTenthCap; positivity
  change (x ≤ if A < C then min (farTenthCap - 1) (A / (C - A)) else farTenthCap - 1) ↔
    x < farTenthCap ∧ C * x ≤ A * (x + 1)
  have hCapIff : x ≤ farTenthCap - 1 ↔ x < farTenthCap := by omega
  by_cases hDiff : A < C
  · have hDiv : x ≤ A / (C - A) ↔ C * x ≤ A * (x + 1) := by
      rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hDiff), split_cross_product hDiff.le,
        Nat.mul_add, Nat.mul_one, Nat.add_le_add_iff_left]
    rw [if_pos hDiff, le_min_iff, hCapIff, hDiv]
  · have hCross : C * x ≤ A * (x + 1) :=
      (Nat.mul_le_mul_right _ (Nat.le_of_not_gt hDiff)).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _))
    rw [if_neg hDiff, hCapIff]
    exact ⟨fun hx => ⟨hx, hCross⟩, And.left⟩

private theorem far_tenth_upper_cross_at_of_exact {B x : ℕ} {R I : ℕ × ℕ}
    (hB : 0 < B) (hI : RoundValid R I) (hDen : 0 < R.2) (hx : 0 < x)
    (hUpper : 2 ≤ ((farTenthTailNumAt B : ℚ) / farTenthTailDenAt B) * ((R.1 : ℚ) / R.2) * W x) :
    (2 * roundScale * farTenthTailDenAt B) * x ≤ (I.2 * farTenthTailNumAt B) * (x + 1) := by
  have hBQ : (0 : ℚ) < R.2 := by exact_mod_cast hDen
  have hxQ : (0 : ℚ) < x := by exact_mod_cast hx
  have hDQ : (0 : ℚ) < farTenthTailDenAt B := by
    have hD : 0 < farTenthTailDenAt B := by unfold farTenthTailDenAt; positivity
    exact_mod_cast hD
  rw [weight_ratio hx, div_mul_div_comm, div_mul_div_comm,
    le_div_iff₀ (mul_pos (mul_pos hDQ hBQ) hxQ)] at hUpper
  have hUpperNat : 2 * ((farTenthTailDenAt B * R.2) * x) ≤
      (farTenthTailNumAt B * R.1) * (x + 1) := by exact_mod_cast hUpper
  refine Nat.le_of_mul_le_mul_right ?_ hDen
  calc
    ((2 * roundScale * farTenthTailDenAt B) * x) * R.2 =
        roundScale * (2 * ((farTenthTailDenAt B * R.2) * x)) := by ac_rfl
    _ ≤ roundScale * ((farTenthTailNumAt B * R.1) * (x + 1)) := Nat.mul_le_mul_left _ hUpperNat
    _ = ((roundScale * R.1) * farTenthTailNumAt B) * (x + 1) := by ac_rfl
    _ ≤ ((I.2 * R.2) * farTenthTailNumAt B) * (x + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (raw_le_rounded_upper hI))
    _ = ((I.2 * farTenthTailNumAt B) * (x + 1)) * R.2 := by ac_rfl

/-- The abundance bounds put the tenth prime in the inclusive rounded interval. -/
theorem far_tenth_mem_rounded_window_at {B : ℕ} {R I : ℕ × ℕ} {y x : ℕ}
    (hB : 0 < B) (hI : RoundValid R I) (hDen : 0 < R.2) (hyx : y < x) (hxCap : x < farTenthCap)
    (hRaw : ((R.1 : ℚ) / R.2) * W x < 2)
    (hUpper : 2 ≤ ((farTenthTailNumAt B : ℚ) / farTenthTailDenAt B) * ((R.1 : ℚ) / R.2) * W x) :
    farTenthLower I y ≤ x ∧ x ≤ farTenthUpperAt B I := by
  have hx : 0 < x := (Nat.zero_le y).trans_lt hyx
  have hBQ : (0 : ℚ) < R.2 := by exact_mod_cast hDen
  have hxQ : (0 : ℚ) < x := by exact_mod_cast hx
  rw [weight_ratio hx, div_mul_div_comm, div_lt_iff₀ (mul_pos hBQ hxQ)] at hRaw
  have hRawNat : R.1 * (x + 1) < 2 * (R.2 * x) := by exact_mod_cast hRaw
  have hR : R.1 < 2 * R.2 := by
    apply (Nat.mul_lt_mul_left hx).mp
    calc
      x * R.1 ≤ (x + 1) * R.1 := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = R.1 * (x + 1) := Nat.mul_comm _ _
      _ < 2 * (R.2 * x) := hRawNat
      _ = x * (2 * R.2) := by ac_rfl
  have hRound : roundLower I < x := by
    by_contra! hNot
    exact hRawNat.not_ge (raw_ge_of_le_round_lower hI (low_lt_twice_scale hI hDen hR) hNot)
  exact ⟨max_le (Nat.succ_le_of_lt hyx) (Nat.succ_le_of_lt hRound),
    far_tenth_le_upper_at_iff.mpr ⟨hxCap, far_tenth_upper_cross_at_of_exact hB hI hDen hx hUpper⟩⟩

#print axioms far_tenth_upper_at_old_floor
#print axioms far_tenth_tail_ratio_at_eq
#print axioms far_tenth_le_upper_at_iff
#print axioms far_tenth_mem_rounded_window_at

end OMA.Erdos1052Z11FarTenthRoundedWindowAt
