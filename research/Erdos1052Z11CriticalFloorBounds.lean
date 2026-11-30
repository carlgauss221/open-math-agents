import Erdos1052Z11NearFourthThresholdArithmetic

namespace OMA.Erdos1052Z11CriticalFloorBounds

open OMA.Erdos1052Z11NearFourthThresholds (criticalGap criticalLower)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

/-- Lower threshold using the integer part of the previous threshold. -/
def floorWindowLower (t v : ℕ) : ℕ :=
  t * (v + 1) / (v - t)

def floorWindowUpperDenominator (t v k : ℕ) : ℕ :=
  (k + 1) * v - (k + 2 + v) * (t + 1)

/-- Upper threshold using the next integer above the previous threshold. -/
def floorWindowUpper (t v k : ℕ) : ℕ :=
  (k + 2) * (t + 1) * (v + 1) / floorWindowUpperDenominator t v k

theorem floor_window_lower_le {A B v : ℕ} (hAB : A < 2 * B)
    (hRaw : A * (v + 1) < 2 * (B * v)) :
    floorWindowLower (lowerThreshold (A, B)) v ≤ lowerThreshold (extendProducts (A, B) v) := by
  let d := 2 * B - A
  let t := A / d
  have hdPos : 0 < d := Nat.sub_pos_of_lt hAB
  have hdSum : d + A = 2 * B := Nat.sub_add_cancel hAB.le
  have hdT : d * t ≤ A := by
    simpa only [t, Nat.mul_comm] using Nat.div_mul_le_self A d
  have hDenEq : 2 * (B * v) - A * (v + 1) = d * v - A := by
    have hLeft : 2 * (B * v) = d * v + A * v := by
      calc
        _ = (2 * B) * v := by ring
        _ = (d + A) * v := by rw [hdSum]
        _ = _ := Nat.add_mul _ _ _
    rw [hLeft, Nat.mul_add, Nat.mul_one]
    omega
  have hDen : d * v - A ≤ d * (v - t) := by
    rw [Nat.mul_sub]
    exact Nat.sub_le_sub_left hdT _
  have hDenPos : 0 < d * v - A := by
    rw [← hDenEq]
    exact Nat.sub_pos_of_lt hRaw
  have hNum : d * (t * (v + 1)) ≤ A * (v + 1) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hdT
  calc
    floorWindowLower (lowerThreshold (A, B)) v = t * (v + 1) / (v - t) := rfl
    _ = (d * (t * (v + 1))) / (d * (v - t)) :=
      (Nat.mul_div_mul_left _ _ hdPos).symm
    _ ≤ A * (v + 1) / (d * v - A) := Nat.div_le_div hNum hDen hDenPos.ne'
    _ = lowerThreshold (extendProducts (A, B) v) := by
      rw [← hDenEq]
      rfl

theorem critical_lower_le_floor_window_upper {A B v k : ℕ} (hAB : A < 2 * B)
    (hGap : 0 < floorWindowUpperDenominator (lowerThreshold (A, B)) v k) :
    criticalLower (extendProducts (A, B) v) k ≤ floorWindowUpper (lowerThreshold (A, B)) v k := by
  let d := 2 * B - A
  let t := A / d
  have hdPos : 0 < d := Nat.sub_pos_of_lt hAB
  have hdSum : d + A = 2 * B := Nat.sub_add_cancel hAB.le
  have hStep : A / d < t + 1 := Nat.lt_succ_self _
  have hA : A ≤ d * (t + 1) := by
    simpa only [Nat.mul_comm] using ((Nat.div_lt_iff_lt_mul hdPos).mp hStep).le
  have hDenEq : criticalGap (extendProducts (A, B) v) k =
      (k + 1) * d * v - (k + 2 + v) * A := by
    have hLeft : 2 * (k + 1) * (B * v) = (k + 1) * d * v + (k + 1) * A * v := by
      calc
        _ = (k + 1) * (2 * B) * v := by ring
        _ = (k + 1) * (d + A) * v := by rw [hdSum]
        _ = _ := by ring
    have hRight : (k + 2) * (A * (v + 1)) =
        (k + 2 + v) * A + (k + 1) * A * v := by ring
    change 2 * (k + 1) * (B * v) - (k + 2) * (A * (v + 1)) = _
    rw [hLeft, hRight]
    omega
  have hDen : d * floorWindowUpperDenominator t v k ≤ criticalGap (extendProducts (A, B) v) k := by
    rw [hDenEq]
    calc
      _ = (k + 1) * d * v - (k + 2 + v) * (d * (t + 1)) := by
        unfold floorWindowUpperDenominator
        rw [Nat.mul_sub]
        congr 1 <;> ring
      _ ≤ _ := Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hA) _
  have hNum : (k + 2) * (A * (v + 1)) ≤ d * ((k + 2) * (t + 1) * (v + 1)) := by
    calc
      _ ≤ (k + 2) * (d * (t + 1) * (v + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA)
      _ = _ := by ring
  have hDenPos : 0 < d * floorWindowUpperDenominator t v k := Nat.mul_pos hdPos hGap
  calc
    criticalLower (extendProducts (A, B) v) k =
        (k + 2) * (A * (v + 1)) / criticalGap (extendProducts (A, B) v) k := rfl
    _ ≤ d * ((k + 2) * (t + 1) * (v + 1)) / (d * floorWindowUpperDenominator t v k) :=
      Nat.div_le_div hNum hDen hDenPos.ne'
    _ = floorWindowUpper (lowerThreshold (A, B)) v k := Nat.mul_div_mul_left _ _ hdPos

end OMA.Erdos1052Z11CriticalFloorBounds
