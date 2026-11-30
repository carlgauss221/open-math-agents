import Erdos1052Z11NearExactTenSeedWindowBalance
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeedWindowRound

open OMA.Erdos1052Z11NearExactTenSeedWindowBalance
  (seedWindowNum seedWindowDen seedWindowUpper seed_window_upper_lt_of_threshold)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private seedFactorNum seedFactorDen from Erdos1052Z11NearExactTenSeedWindowBalance

set_option exponentiation.threshold 512
set_option maxRecDepth 20000

/-- An upper endpoint depending only on the integer unseeded threshold. -/
def roundedSeedWindowUpper (T : ℕ) : ℕ := T + 1 + (T + 1) / 2 ^ 32

theorem seed_window_upper_le_rounded {R : ℕ × ℕ}
    (hRaw : R.1 < 2 * R.2) (hThreshold : lowerThreshold R ≤ 17 * 10 ^ 28) :
    seedWindowUpper R ≤ roundedSeedWindowUpper (lowerThreshold R) := by
  let B := lowerThreshold R + 1
  let Q : ℕ := 2 ^ 32
  let M := (Q + 1) * B
  let K := 17 * 10 ^ 28 + 1
  let S := seedFactorNum - seedFactorDen
  have hS : seedFactorDen + S = seedFactorNum := by
    have h : seedFactorDen ≤ seedFactorNum := by decide +kernel
    exact Nat.add_sub_of_le h
  have hB : B ≤ K := Nat.add_le_add_right hThreshold 1
  have hBound : (Q + M) * S < seedFactorDen := by
    have hFinal : (Q + (Q + 1) * K) * S < seedFactorDen := by
      dsimp only [Q, K, S]
      decide +kernel
    exact (Nat.mul_le_mul_right S
      (Nat.add_le_add_left (Nat.mul_le_mul_left (Q + 1) hB) Q)).trans_lt hFinal
  have hFactor : (Q + M) * seedFactorNum < (Q + 1) * (B + 1) * seedFactorDen := by
    have hStep : (Q + 1) * (B + 1) = Q + M + 1 := by dsimp only [M]; ring
    rw [← hS, Nat.mul_add, hStep, Nat.add_mul (Q + M) 1, Nat.one_mul]
    exact Nat.add_lt_add_left hBound _
  have hGapPos : 0 < 2 * R.2 - R.1 := Nat.sub_pos_of_lt hRaw
  have hRawCross : R.1 < B * (2 * R.2 - R.1) :=
    (Nat.div_lt_iff_lt_mul hGapPos).mp (Nat.lt_succ_self (lowerThreshold R))
  have hScale : (B + 1) * R.1 ≤ B * (2 * R.2) := by
    have hSplit : B * (2 * R.2 - R.1) + B * R.1 = B * (2 * R.2) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hRaw.le]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hPos : 0 < 2 * R.2 := (Nat.zero_le _).trans_lt hRaw
  have hScaled : (B + 1) * ((Q + M) * seedWindowNum R.1) <
      (B + 1) * (M * seedWindowDen R.2) := calc
    _ = ((Q + M) * seedFactorNum) * ((B + 1) * R.1) := by unfold seedWindowNum; ac_rfl
    _ ≤ ((Q + M) * seedFactorNum) * (B * (2 * R.2)) := Nat.mul_le_mul_left _ hScale
    _ = ((Q + M) * seedFactorNum) * B * (2 * R.2) := by ac_rfl
    _ < ((Q + 1) * (B + 1) * seedFactorDen) * B * (2 * R.2) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hFactor (Nat.succ_pos _)) hPos
    _ = _ := by unfold seedWindowDen; dsimp only [M]; ac_rfl
  have hCross := Nat.lt_of_mul_lt_mul_left hScaled
  have hNumLt := (seed_window_upper_lt_of_threshold hRaw hThreshold).1
  let D := seedWindowDen R.2 - seedWindowNum R.1
  let U := seedWindowUpper R
  have hD : 0 < D := Nat.sub_pos_of_lt hNumLt
  have hSplit : M * D + M * seedWindowNum R.1 = M * seedWindowDen R.2 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hNumLt.le]
  have hCross' : Q * seedWindowNum R.1 < M * D := by
    rw [Nat.add_mul, ← hSplit] at hCross
    exact Nat.lt_of_add_lt_add_right hCross
  have hAdjusted : U * Q ≤ M := by
    have hU : U * D ≤ seedWindowNum R.1 := Nat.div_mul_le_self _ _
    have hMult : (U * Q) * D < M * D := calc
      _ = Q * (U * D) := by ac_rfl
      _ ≤ Q * seedWindowNum R.1 := Nat.mul_le_mul_left Q hU
      _ < M * D := hCross'
    exact (Nat.lt_of_mul_lt_mul_right hMult).le
  have hQuot : U ≤ M / Q :=
    (Nat.le_div_iff_mul_le (by decide : 0 < Q)).mpr hAdjusted
  have hRound : M / Q = roundedSeedWindowUpper (lowerThreshold R) := by
    unfold roundedSeedWindowUpper
    dsimp only [M]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (Q * B), Nat.add_mul_div_left _ _ (by decide : 0 < Q)]
    exact Nat.add_comm (B / Q) B
  exact hRound ▸ hQuot

end OMA.Erdos1052Z11NearExactTenSeedWindowRound
