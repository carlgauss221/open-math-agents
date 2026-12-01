import Erdos1052Z11FarPrefixAbundanceGate361Data
import Erdos1052Z11TenPrefixRanges

namespace OMA.Erdos1052Z11NearOrderedSmallMinimaAtTwenty

open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361
  (farPrefixGate361 farPrefixAlpha361 farPrefixBeta361)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem raw_lt_of_gate {R : ℕ × ℕ} {k x : ℕ} (hGate : farPrefixGate361 R k x) :
    R.1 < 2 * R.2 := by
  by_contra! hLarge
  exact hGate.1.not_ge ((Nat.mul_le_mul_right x hLarge).trans
    (Nat.mul_le_mul_left R.1 (Nat.le_succ x)))

theorem threshold_lt_of_gate {R : ℕ × ℕ} {k x : ℕ} (hGate : farPrefixGate361 R k x) :
    lowerThreshold R < x := by
  have hRaw := raw_lt_of_gate hGate
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hRaw)).mpr
  have hCross := hGate.1
  rw [Nat.mul_add, Nat.mul_one] at hCross
  have hSplit : x * (2 * R.2 - R.1) + R.1 * x = (2 * R.2) * x := by
    rw [Nat.mul_comm x, ← Nat.add_mul, Nat.sub_add_cancel hRaw.le]
  omega

/-- A threshold bound gives an absolute cutoff through the integer gate.
The comparison includes the six large weights and the two seed weights. -/
theorem lt_of_gate_and_threshold {R : ℕ × ℕ} {k x H L : ℕ}
    (hGate : farPrefixGate361 R k x) (hThreshold : lowerThreshold R ≤ H)
    (hCap : k * ((10 : ℕ) ^ 45) ^ 8 * (H + 2) <
      (L + 1) * (((10 : ℕ) ^ 45) ^ 8 * (H + 2) - (10 ^ 45 + 1) ^ 8 * (H + 1))) :
    x < L := by
  let M := ((10 : ℕ) ^ 45) ^ 8
  let N := ((10 : ℕ) ^ 45 + 1) ^ 8
  let D := M * (H + 2) - N * (H + 1)
  let α := farPrefixAlpha361 R
  let β := farPrefixBeta361 R
  change k * M * (H + 2) < (L + 1) * D at hCap
  have hRaw := raw_lt_of_gate hGate
  have hBPos : 0 < 2 * R.2 := (Nat.zero_le _).trans_lt hRaw
  have hDiff : 0 < 2 * R.2 - R.1 := Nat.sub_pos_of_lt hRaw
  have hDiv : R.1 < (H + 1) * (2 * R.2 - R.1) :=
    (Nat.div_lt_iff_lt_mul hDiff).mp (Nat.lt_succ_of_le hThreshold)
  have hCross : R.1 * (H + 2) < 2 * R.2 * (H + 1) := by
    calc
      _ = R.1 + (H + 1) * R.1 := by ring
      _ < (H + 1) * (2 * R.2 - R.1) + (H + 1) * R.1 := Nat.add_lt_add_right hDiv _
      _ = (H + 1) * ((2 * R.2 - R.1) + R.1) := (Nat.mul_add ..).symm
      _ = _ := by rw [Nat.sub_add_cancel hRaw.le, Nat.mul_comm (H + 1)]
  have hBetaCross : β * (H + 2) ≤ (2 * R.2) * (N * (H + 1)) := calc
    _ = N * (R.1 * (H + 2)) := by
      change (R.1 * N) * (H + 2) = _
      ac_rfl
    _ ≤ N * ((2 * R.2) * (H + 1)) := Nat.mul_le_mul_left _ hCross.le
    _ = _ := by ac_rfl
  have hAlphaCross : α * (H + 2) = (2 * R.2) * (M * (H + 2)) := by
    change ((2 * R.2) * M) * (H + 2) = _
    rw [Nat.mul_assoc]
  have hGap : (2 * R.2) * D ≤ (α - β) * (H + 2) := by
    dsimp only [D]
    rw [Nat.mul_sub, Nat.sub_mul, hAlphaCross]
    exact Nat.sub_le_sub_left hBetaCross _
  by_contra! hx
  have hImpossible : (2 * R.2) * ((L + 1) * D) ≤ (2 * R.2) * (k * M * (H + 2)) := calc
    _ = ((2 * R.2) * D) * (L + 1) := by
      rw [Nat.mul_comm (L + 1) D, ← Nat.mul_assoc]
    _ ≤ (α - β) * (H + 2) * (x + 1) := Nat.mul_le_mul hGap (Nat.succ_le_succ hx)
    _ = ((α - β) * (x + 1)) * (H + 2) := by ac_rfl
    _ ≤ (k * α) * (H + 2) := Nat.mul_le_mul_right _ hGate.2
    _ = _ := by
      change (k * ((2 * R.2) * M)) * (H + 2) = _
      ac_rfl
  exact (Nat.mul_lt_mul_of_pos_left hCap hBPos).not_ge hImpossible

#print axioms lt_of_gate_and_threshold

end OMA.Erdos1052Z11NearOrderedSmallMinimaAtTwenty
