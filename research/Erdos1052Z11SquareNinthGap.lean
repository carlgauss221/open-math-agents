import Erdos1052Z11TenPrefixRanges
import Erdos1052Z11SingleExteriorGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SquareNinthGap

open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private weight_ratio from Erdos1052Z11FifthPrefixGapSieve

private def roundingScale : ℕ := 2 ^ 256
private def gapScale : ℕ := 2 ^ 232

private def roundedDown (R : ℕ × ℕ) : ℕ := R.1 * roundingScale / R.2
private def roundedUp (R : ℕ × ℕ) : ℕ := (R.1 * roundingScale + R.2 - 1) / R.2

private def firstNinth (R : ℕ × ℕ) (w : ℕ) : ℕ :=
  let N := roundingScale * w
  let lowA := roundedDown R * (w + 1)
  max (w + 1) (lowA / (2 * N - lowA) + 1)

/-- Test the rounded upper abundance at the lower bound for the ninth prime. -/
def squareNinthGapCheck (R : ℕ × ℕ) (w : ℕ) : Bool :=
  let N := roundingScale * w
  let z0 := firstNinth R w
  decide (N * z0 < gapScale * (2 * N * z0 - roundedUp R * (w + 1) * (z0 + 1)))

private theorem extended_cross_le {a b c d : ℕ} (w : ℕ) (h : a * d ≤ c * b) :
    a * (w + 1) * (d * w) ≤ c * (w + 1) * (b * w) := by
  calc
    _ = (a * d) * ((w + 1) * w) := by ac_rfl
    _ ≤ (c * b) * ((w + 1) * w) := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

private theorem threshold_extension_lt_iff {A N z : ℕ} (hA : A < 2 * N) :
    A / (2 * N - A) < z ↔ A * (z + 1) < 2 * N * z := by
  rw [Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hA), Nat.mul_add, Nat.mul_one]
  have hSplit : z * (2 * N - A) + A * z = 2 * N * z := by
    rw [Nat.mul_comm z, ← Nat.add_mul, Nat.sub_add_cancel hA.le]
  omega

private theorem first_ninth_le {R : ℕ × ℕ} {w z : ℕ}
    (hw : 0 < w) (hRaw : (extendProducts R w).1 < 2 * (extendProducts R w).2)
    (hwz : w < z) (hThreshold : lowerThreshold (extendProducts R w) < z) :
    firstNinth R w ≤ z := by
  let E := extendProducts R w
  let N := roundingScale * w
  let lowA := roundedDown R * (w + 1)
  have hQ : 0 < roundingScale := by decide
  have hN : 0 < N := Nat.mul_pos hQ hw
  have hLower : lowA * E.2 ≤ E.1 * N :=
    extended_cross_le (a := roundedDown R) (b := roundingScale) (c := R.1) (d := R.2) w
      (Nat.div_mul_le_self _ _)
  have hProper : lowA < 2 * N := Nat.lt_of_mul_lt_mul_right (calc
    lowA * E.2 ≤ E.1 * N := hLower
    _ < (2 * E.2) * N := Nat.mul_lt_mul_of_pos_right hRaw hN
    _ = (2 * N) * E.2 := by ac_rfl)
  have hTrue : E.1 * (z + 1) < 2 * E.2 * z := (threshold_extension_lt_iff hRaw).mp hThreshold
  have hRounded : lowA * (z + 1) < 2 * N * z := Nat.lt_of_mul_lt_mul_right (calc
    lowA * (z + 1) * E.2 = (lowA * E.2) * (z + 1) := by ac_rfl
    _ ≤ (E.1 * roundingScale * w) * (z + 1) := by
      simpa only [N, Nat.mul_assoc] using Nat.mul_le_mul_right (z + 1) hLower
    _ = N * (E.1 * (z + 1)) := by dsimp only [N]; ac_rfl
    _ < N * (2 * E.2 * z) := Nat.mul_lt_mul_of_pos_left hTrue hN
    _ = (2 * N * z) * E.2 := by ac_rfl)
  exact max_le (Nat.succ_le_of_lt hwz)
    (Nat.succ_le_of_lt ((threshold_extension_lt_iff hProper).mpr hRounded))

/-- The checked rounded margin is also a strict lower bound for the exact gap. -/
theorem square_ninth_gap_bound_of_check {R : ℕ × ℕ} {w z : ℕ}
    (hB : 0 < R.2) (hw : 0 < w)
    (hRaw : (extendProducts R w).1 < 2 * (extendProducts R w).2)
    (hwz : w < z) (hThreshold : lowerThreshold (extendProducts R w) < z)
    (hCheck : squareNinthGapCheck R w = true) :
    (1 : ℚ) / 2 ^ 232 < 2 - (((extendProducts R w).1 : ℚ) / (extendProducts R w).2) * W z := by
  let E := extendProducts R w
  let z0 := firstNinth R w
  let N := roundingScale * w
  let highA := roundedUp R * (w + 1)
  let D := N * z0
  let A := highA * (z0 + 1)
  have hz0 : 0 < z0 := (Nat.succ_pos w).trans_le (le_max_left _ _)
  have hzMin : z0 ≤ z := first_ninth_le hw hRaw hwz hThreshold
  have hN : 0 < N := Nat.mul_pos (by decide) hw
  have hD : 0 < D := Nat.mul_pos hN hz0
  have hS : 0 < gapScale := by decide
  have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
  have hDQ : (0 : ℚ) < D := by exact_mod_cast hD
  have hSQ : (0 : ℚ) < gapScale := by exact_mod_cast hS
  have hRoundedCross : E.1 * N ≤ highA * E.2 :=
    extended_cross_le (a := R.1) (b := R.2) (c := roundedUp R) (d := roundingScale) w
      ((Nat.le_mul_iff_le_left hB).mpr le_rfl)
  have hEDen : 0 < E.2 := Nat.mul_pos hB hw
  have hEDenQ : (0 : ℚ) < E.2 := by exact_mod_cast hEDen
  have hBaseUpper : ((E.1 : ℚ) / E.2) ≤ (highA : ℚ) / N :=
    (div_le_div_iff₀ hEDenQ hNQ).mpr (by exact_mod_cast hRoundedCross)
  have hWeightedUpper : ((E.1 : ℚ) / E.2) * W z ≤ (A : ℚ) / D := by
    calc
      _ ≤ ((highA : ℚ) / N) * W z0 := mul_le_mul hBaseUpper (weight_antitone_of_pos hz0 hzMin)
        (zero_le_one.trans (weight_one z)) (div_nonneg (by positivity) hNQ.le)
      _ = _ := by
        rw [weight_ratio hz0, div_mul_div_comm]
        simp only [A, D, Nat.cast_mul]
  change decide (N * z0 < gapScale * (2 * N * z0 - A)) = true at hCheck
  have hInt : D < gapScale * (2 * D - A) := by
    simpa only [D, Nat.mul_assoc] using of_decide_eq_true hCheck
  have hALe : A ≤ 2 * D := by
    by_contra! hGt
    rw [Nat.sub_eq_zero_of_le hGt.le, Nat.mul_zero] at hInt
    exact (Nat.not_lt_zero _) hInt
  have hIntQ : (D : ℚ) < ((gapScale * (2 * D - A) : ℕ) : ℚ) := by exact_mod_cast hInt
  simp only [Nat.cast_mul, Nat.cast_sub hALe, Nat.cast_ofNat] at hIntQ
  have hRoundedGap : (1 : ℚ) / gapScale < 2 - (A : ℚ) / D := by
    calc
      _ < (2 * (D : ℚ) - (A : ℚ)) / (D : ℚ) :=
        (div_lt_div_iff₀ hSQ hDQ).mpr (by simpa only [one_mul, mul_comm] using hIntQ)
      _ = _ := by rw [sub_div, mul_div_cancel_right₀ _ hDQ.ne']
  exact hRoundedGap.trans_le (sub_le_sub_left hWeightedUpper 2)

/-- The rounded gap exceeds the maximum correction in the square case. -/
theorem square_ninth_gap_of_check {R : ℕ × ℕ} {w z : ℕ}
    (hB : 0 < R.2) (hw : 0 < w)
    (hRaw : (extendProducts R w).1 < 2 * (extendProducts R w).2)
    (hwz : w < z) (hThreshold : lowerThreshold (extendProducts R w) < z)
    (hCheck : squareNinthGapCheck R w = true) :
    (126 : ℚ) / 10 ^ 130 < 2 - (((extendProducts R w).1 : ℚ) / (extendProducts R w).2) * W z :=
  (by decide +kernel : (126 : ℚ) / 10 ^ 130 < 1 / 2 ^ 232).trans
    (square_ninth_gap_bound_of_check hB hw hRaw hwz hThreshold hCheck)

end OMA.Erdos1052Z11SquareNinthGap
