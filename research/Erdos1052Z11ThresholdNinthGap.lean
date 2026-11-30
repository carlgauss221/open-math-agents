import Erdos1052Z11SquareNinthGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace OMA.Erdos1052Z11ThresholdNinthGap

open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private threshold_extension_lt_iff from Erdos1052Z11SquareNinthGap
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private weight_ratio from Erdos1052Z11FifthPrefixGapSieve

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

/-- Scale for the enclosing interval of the seventh-prefix threshold. -/
def thresholdScale : ℕ := 2 ^ 64

def scaledThreshold (R : ℕ × ℕ) : ℕ :=
  thresholdScale * R.1 / (2 * R.2 - R.1)

theorem scaled_threshold_div (R : ℕ × ℕ) :
    scaledThreshold R / thresholdScale = lowerThreshold R := by
  unfold scaledThreshold lowerThreshold
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm (2 * R.2 - R.1)]
  exact Nat.mul_div_mul_left _ _ (by decide : 0 < thresholdScale)

private def firstNinth (L w : ℕ) : ℕ :=
  max (w + 1) (L * (w + 1) / (thresholdScale * w - L) + 1)

/-- Decide the ninth gap from a scaled lower bound on the seventh threshold. -/
def thresholdNinthGapCheck (L w : ℕ) : Bool :=
  let z := firstNinth L w
  let U := L + 1
  let wz := w * z
  decide ((thresholdScale + U) * wz <
    2 ^ 233 * (thresholdScale * wz - U * (w + z + 1)))

private theorem threshold_between {A B : ℕ} (hA : A < 2 * B) :
    let L := scaledThreshold (A, B)
    let D := 2 * B - A
    L * D ≤ thresholdScale * A ∧ thresholdScale * A < (L + 1) * D := by
  dsimp only [scaledThreshold]
  exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hA)).mp
    (Nat.lt_succ_self _)⟩

private theorem first_ninth_le {A B w z : ℕ}
    (hA : A < 2 * B) (hAw : A * (w + 1) < 2 * (B * w))
    (hwz : w < z) (hz : A * (w + 1) / (2 * (B * w) - A * (w + 1)) < z) :
    firstNinth (scaledThreshold (A, B)) w ≤ z := by
  let L := scaledThreshold (A, B)
  let D := 2 * B - A
  let Q := thresholdScale
  have hD : 0 < D := Nat.sub_pos_of_lt hA
  have hQ : 0 < Q := by decide
  have hSplit : D + A = 2 * B := Nat.sub_add_cancel hA.le
  have hAw' : A < D * w := by
    have h := congrArg (· * w) hSplit
    rw [Nat.add_mul, Nat.mul_assoc] at h
    rw [Nat.mul_add, Nat.mul_one] at hAw
    omega
  have hL : L * D ≤ Q * A := (threshold_between hA).1
  have hLQ : L < Q * w := by
    apply Nat.lt_of_mul_lt_mul_right (a := D)
    calc
      L * D ≤ Q * A := hL
      _ < Q * (D * w) := Nat.mul_lt_mul_of_pos_left hAw' hQ
      _ = (Q * w) * D := by ac_rfl
  have hAz := (threshold_extension_lt_iff hAw).mp hz
  have hCross : A * (w + z + 1) < D * (w * z) := by
    have h := congrArg (· * (w * z)) hSplit
    rw [Nat.add_mul, Nat.mul_assoc] at h
    have hPoly : A * (w + 1) * (z + 1) = A * (w * z) + A * (w + z + 1) := by ring
    rw [hPoly, show 2 * (B * w) * z = 2 * (B * (w * z)) by ac_rfl] at hAz
    omega
  have hLower : L * (w + z + 1) < Q * (w * z) := by
    apply Nat.lt_of_mul_lt_mul_right (a := D)
    calc
      L * (w + z + 1) * D = (L * D) * (w + z + 1) := by ac_rfl
      _ ≤ (Q * A) * (w + z + 1) := Nat.mul_le_mul_right _ hL
      _ = Q * (A * (w + z + 1)) := Nat.mul_assoc ..
      _ < Q * (D * (w * z)) := Nat.mul_lt_mul_of_pos_left hCross hQ
      _ = Q * (w * z) * D := by ac_rfl
  have hDifference : L * (w + 1) < (Q * w - L) * z := by
    have h := congrArg (· * z) (Nat.sub_add_cancel hLQ.le)
    rw [Nat.add_mul, Nat.mul_assoc] at h
    have hSum : L * (w + z + 1) = L * (w + 1) + L * z := by ring
    rw [hSum] at hLower
    omega
  exact max_le (Nat.succ_le_of_lt hwz)
    (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hLQ)).mpr (by
      simpa only [Nat.mul_comm z (Q * w - L)] using hDifference)))

/-- A successful rounded check gives a strict lower bound for the exact gap. -/
theorem ninth_gap_of_threshold_check {R : ℕ × ℕ} {w z : ℕ}
    (hw : 0 < w) (hwz : w < z)
    (hRaw : (extendProducts R w).1 < 2 * (extendProducts R w).2)
    (hThreshold : lowerThreshold (extendProducts R w) < z)
    (hCheck : thresholdNinthGapCheck (scaledThreshold R) w = true) :
    (1 : ℚ) / 2 ^ 232 < 2 - (((extendProducts R w).1 : ℚ) / (extendProducts R w).2) * W z := by
  rcases R with ⟨A,B⟩
  change A * (w + 1) < 2 * (B * w) at hRaw
  change A * (w + 1) / (2 * (B * w) - A * (w + 1)) < z at hThreshold
  have hA : A < 2 * B := by
    apply Nat.lt_of_mul_lt_mul_right (a := w)
    exact (Nat.mul_le_mul_left A (Nat.le_succ w)).trans_lt (by
      simpa only [Nat.mul_assoc] using hRaw)
  let Q := thresholdScale
  let L := scaledThreshold (A, B)
  let U := L + 1
  let z0 := firstNinth L w
  let N := (Q + U) * (w * z0)
  let G := Q * (w * z0) - U * (w + z0 + 1)
  have hQ : 0 < Q := by decide
  have hB : 0 < B := by omega
  have hz0 : 0 < z0 := (Nat.succ_pos w).trans_le (le_max_left _ _)
  have hz0Le : z0 ≤ z := first_ninth_le hA hRaw hwz hThreshold
  have hQUR : (0 : ℚ) < (Q + U : ℕ) := by exact_mod_cast (show 0 < Q + U by omega)
  have hBQ : (0 : ℚ) < B := by exact_mod_cast hB
  have hwQ : (0 : ℚ) < w := by exact_mod_cast hw
  have hz0Q : (0 : ℚ) < z0 := by exact_mod_cast hz0
  have hN : 0 < N := Nat.mul_pos (by omega) (Nat.mul_pos hw hz0)
  have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
  have hUpper := (threshold_between hA).2
  change Q * A < U * (2 * B - A) at hUpper
  have hUpperCross : A * (Q + U) ≤ (2 * U) * B := by
    rw [Nat.mul_add]
    have h := congrArg (U * ·) (Nat.sub_add_cancel hA.le)
    rw [Nat.mul_add] at h
    rw [Nat.mul_comm A Q, Nat.mul_comm A U]
    rw [show 2 * U * B = U * (2 * B) by ac_rfl]
    omega
  have hRat : (A : ℚ) / B ≤ (2 * U : ℚ) / (Q + U : ℕ) :=
    (div_le_div_iff₀ hBQ hQUR).mpr (by exact_mod_cast hUpperCross)
  have hCheckNat : N < 2 ^ 233 * G := of_decide_eq_true hCheck
  have hGle : U * (w + z0 + 1) ≤ Q * (w * z0) := by
    by_contra! h
    have hG : G = 0 := Nat.sub_eq_zero_of_le h.le
    rw [hG, Nat.mul_zero] at hCheckNat
    exact (Nat.not_lt_zero _) hCheckNat
  have hRatioCheck : (1 : ℚ) / 2 ^ 232 < 2 * (G : ℚ) / (N : ℚ) := by
    apply (div_lt_div_iff₀ (by positivity) hNQ).mpr
    have hInt : (N : ℚ) < (2 : ℚ) ^ 233 * (G : ℚ) := by exact_mod_cast hCheckNat
    rw [show (2 : ℚ) ^ 233 = 2 * 2 ^ 232 by norm_num [pow_succ]] at hInt
    simpa only [one_mul, mul_assoc, mul_left_comm, mul_comm] using hInt
  have hGapEq :
      2 * (G : ℚ) / (N : ℚ) = 2 - ((2 * U : ℚ) / (Q + U : ℕ)) * W w * W z0 := by
    rw [weight_ratio hw, weight_ratio hz0]
    dsimp only [G, N]
    rw [Nat.cast_sub hGle]
    push_cast
    have hSum : (Q : ℚ) + U ≠ 0 := by positivity
    field_simp [hSum, hwQ.ne', hz0Q.ne']
    ring
  have hExact : (↑(A * (w + 1)) : ℚ) / ↑(B * w) = (A : ℚ) / B * W w := by
    rw [weight_ratio hw, div_mul_div_comm, Nat.cast_mul, Nat.cast_mul]
  have hWeights : (A : ℚ) / B * W w * W z ≤
      ((2 * U : ℚ) / (Q + U : ℕ)) * W w * W z0 :=
    mul_le_mul
      (mul_le_mul_of_nonneg_right hRat (zero_le_one.trans (weight_one w)))
      (weight_antitone_of_pos hz0 hz0Le) (zero_le_one.trans (weight_one z))
      (mul_nonneg (by positivity) (zero_le_one.trans (weight_one w)))
  change _ < 2 - ((↑(A * (w + 1)) : ℚ) / ↑(B * w)) * W z
  rw [hExact]
  exact (hRatioCheck.trans_eq hGapEq).trans_le (sub_le_sub_left hWeights 2)

end OMA.Erdos1052Z11ThresholdNinthGap
