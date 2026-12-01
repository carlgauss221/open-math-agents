import Erdos1052Z11TwelveRoundedBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTenthRoundedWindow

open OMA.Erdos1052Z11TwelveRoundedBounds (RoundValid roundScale roundLower)
open private roundScale_pos seedDen_pos from Erdos1052Z11TwelveRoundedBounds
open private seedNum seedDen weight_ratio from Erdos1052Z11FifthPrefixGapSieve
open private W from Erdos1052Z11Without240283

/-- The exclusive cutoff on the tenth small exterior prime. -/
def farTenthCap : ℕ := 52 * 10 ^ 28

/-- Numerator of the correction for the seeds and eight large exteriors. -/
def farTenthTailNum : ℕ := (10 ^ 60 + 1) * (10 ^ 45 + 1) ^ 8

/-- Denominator of the correction for the seeds and eight large exteriors. -/
def farTenthTailDen : ℕ := 10 ^ 60 * (10 ^ 45) ^ 8

/-- Inclusive lower endpoint after the ninth prime `y`. -/
def farTenthLower (I : ℕ × ℕ) (y : ℕ) : ℕ :=
  max (y + 1) (roundLower I + 1)

/-- Inclusive upper endpoint after applying the tail correction. -/
def farTenthUpper (I : ℕ × ℕ) : ℕ :=
  let A := I.2 * farTenthTailNum
  let C := 2 * roundScale * farTenthTailDen
  if A < C then min (farTenthCap - 1) (A / (C - A)) else farTenthCap - 1

/-- The integer correction is the product of the nine rational weight bounds. -/
theorem far_tenth_tail_ratio_eq :
    (farTenthTailNum : ℚ) / farTenthTailDen = W (10 ^ 60) * W (10 ^ 45) ^ 8 := by
  have h60 : 0 < (10 : ℕ) ^ 60 := by decide
  have h45 : 0 < (10 : ℕ) ^ 45 := by decide
  simp only [weight_ratio h60, weight_ratio h45, div_pow, div_mul_div_comm,
    farTenthTailNum, farTenthTailDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]

set_option exponentiation.threshold 512 in
private theorem raw_le_rounded_upper {R I : ℕ × ℕ} (hI : RoundValid R I) :
    roundScale * R.1 ≤ I.2 * R.2 := by
  have hSeed : seedDen ≤ seedNum := by
    unfold seedDen seedNum
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  refine Nat.le_of_mul_le_mul_right ?_ seedDen_pos
  calc
    (roundScale * R.1) * seedDen = (roundScale * seedDen) * R.1 := by ac_rfl
    _ ≤ (roundScale * seedNum) * R.1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSeed)
    _ ≤ I.2 * seedDen * R.2 := hI.2
    _ = (I.2 * R.2) * seedDen := by ac_rfl

/-- The rounded tests are integer comparisons of the ratio after appending
the tenth weight. The upper rounding is also an upper bound on the raw ratio. -/
theorem far_tenth_rounded_cross_of_exact {R I : ℕ × ℕ} {x : ℕ}
    (hI : RoundValid R I) (hDen : 0 < R.2) (hx : 0 < x)
    (hRaw : ((R.1 : ℚ) / R.2) * W x < 2)
    (hUpper : 2 ≤ ((farTenthTailNum : ℚ) / farTenthTailDen) * ((R.1 : ℚ) / R.2) * W x) :
    I.1 * (x + 1) < (2 * roundScale) * x ∧
      (2 * roundScale * farTenthTailDen) * x ≤ (I.2 * farTenthTailNum) * (x + 1) := by
  have hBQ : (0 : ℚ) < R.2 := by exact_mod_cast hDen
  have hxQ : (0 : ℚ) < x := by exact_mod_cast hx
  have hDQ : (0 : ℚ) < farTenthTailDen := by
    have hD : 0 < farTenthTailDen := by unfold farTenthTailDen; positivity
    exact_mod_cast hD
  rw [weight_ratio hx, div_mul_div_comm, div_lt_iff₀ (mul_pos hBQ hxQ)] at hRaw
  rw [weight_ratio hx, div_mul_div_comm, div_mul_div_comm,
    le_div_iff₀ (mul_pos (mul_pos hDQ hBQ) hxQ)] at hUpper
  have hRawNat : R.1 * (x + 1) < 2 * (R.2 * x) := by exact_mod_cast hRaw
  have hUpperNat : 2 * ((farTenthTailDen * R.2) * x) ≤
      (farTenthTailNum * R.1) * (x + 1) := by exact_mod_cast hUpper
  constructor
  · apply (Nat.mul_lt_mul_left hDen).mp
    calc
      R.2 * (I.1 * (x + 1)) = (I.1 * R.2) * (x + 1) := by ac_rfl
      _ ≤ (roundScale * R.1) * (x + 1) := Nat.mul_le_mul_right _ hI.1
      _ = roundScale * (R.1 * (x + 1)) := by rw [Nat.mul_assoc]
      _ < roundScale * (2 * (R.2 * x)) := Nat.mul_lt_mul_of_pos_left hRawNat roundScale_pos
      _ = R.2 * ((2 * roundScale) * x) := by ac_rfl
  · refine Nat.le_of_mul_le_mul_right ?_ hDen
    calc
      ((2 * roundScale * farTenthTailDen) * x) * R.2 =
          roundScale * (2 * ((farTenthTailDen * R.2) * x)) := by ac_rfl
      _ ≤ roundScale * ((farTenthTailNum * R.1) * (x + 1)) := Nat.mul_le_mul_left _ hUpperNat
      _ = ((roundScale * R.1) * farTenthTailNum) * (x + 1) := by ac_rfl
      _ ≤ ((I.2 * R.2) * farTenthTailNum) * (x + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (raw_le_rounded_upper hI))
      _ = ((I.2 * farTenthTailNum) * (x + 1)) * R.2 := by ac_rfl

private theorem split_cross_product {A C : ℕ} (hAC : A ≤ C) (x : ℕ) :
    C * x = A * x + x * (C - A) := by
  calc
    C * x = (A + (C - A)) * x := by rw [Nat.add_comm A, Nat.sub_add_cancel hAC]
    _ = _ := by rw [Nat.add_mul, Nat.mul_comm (C - A) x]

/-- The upper endpoint can be tested using cross multiplication instead of division. -/
theorem far_tenth_le_upper_iff {I : ℕ × ℕ} {x : ℕ} :
    x ≤ farTenthUpper I ↔ x < farTenthCap ∧
      (2 * roundScale * farTenthTailDen) * x ≤ (I.2 * farTenthTailNum) * (x + 1) := by
  let A := I.2 * farTenthTailNum
  let C := 2 * roundScale * farTenthTailDen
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

/-- Rounded cross multiplication gives the inclusive interval for a
possible tenth prime. -/
theorem far_tenth_mem_rounded_window_of_cross {I : ℕ × ℕ} {y x : ℕ}
    (hyx : y < x) (hxCap : x < farTenthCap)
    (hRaw : I.1 * (x + 1) < (2 * roundScale) * x)
    (hUpper : (2 * roundScale * farTenthTailDen) * x ≤ (I.2 * farTenthTailNum) * (x + 1)) :
    farTenthLower I y ≤ x ∧ x ≤ farTenthUpper I := by
  have hLo : I.1 < 2 * roundScale := by
    apply (Nat.mul_lt_mul_left ((Nat.zero_le y).trans_lt hyx)).mp
    calc
      x * I.1 ≤ (x + 1) * I.1 := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = I.1 * (x + 1) := Nat.mul_comm _ _
      _ < (2 * roundScale) * x := hRaw
      _ = x * (2 * roundScale) := Nat.mul_comm _ _
  rw [split_cross_product hLo.le, Nat.mul_add, Nat.mul_one, Nat.add_lt_add_iff_left] at hRaw
  have hRound : roundLower I < x :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hLo)).mpr hRaw
  exact ⟨max_le (Nat.succ_le_of_lt hyx) (Nat.succ_le_of_lt hRound),
    far_tenth_le_upper_iff.mpr ⟨hxCap, hUpper⟩⟩

/-- Any candidate satisfying the raw and tail-adjusted abundance bounds
belongs to the rounded interval. -/
theorem far_tenth_mem_rounded_window {R I : ℕ × ℕ} {y x : ℕ}
    (hI : RoundValid R I) (hDen : 0 < R.2) (hyx : y < x) (hxCap : x < farTenthCap)
    (hRaw : ((R.1 : ℚ) / R.2) * W x < 2)
    (hUpper : 2 ≤ ((farTenthTailNum : ℚ) / farTenthTailDen) * ((R.1 : ℚ) / R.2) * W x) :
    farTenthLower I y ≤ x ∧ x ≤ farTenthUpper I := by
  obtain ⟨hLo, hHi⟩ := far_tenth_rounded_cross_of_exact hI hDen
    ((Nat.zero_le y).trans_lt hyx) hRaw hUpper
  exact far_tenth_mem_rounded_window_of_cross hyx hxCap hLo hHi

#print axioms far_tenth_tail_ratio_eq
#print axioms far_tenth_rounded_cross_of_exact
#print axioms far_tenth_le_upper_iff
#print axioms far_tenth_mem_rounded_window_of_cross
#print axioms far_tenth_mem_rounded_window

end OMA.Erdos1052Z11FarTenthRoundedWindow
