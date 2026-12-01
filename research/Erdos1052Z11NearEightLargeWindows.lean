import Erdos1052Z11NearEightLargeGap
import Erdos1052Z11NearNineCatalogData
import Erdos1052Z11NearExactTenSeedTraversal
import Mathlib.Tactic.FieldSimp
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEightLargeWindows

open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree near_nine_prime_tree_valid)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (coreTreeWindow)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private mem_core_tree_window from Erdos1052Z11NearExactTenSeedCoreIndex
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 12500
set_option maxHeartbeats 3500000

def nearEightGapDen : ℕ := 10 ^ 45

def nearEightGapNum : ℕ := 16

def nearEightPrefixGap (R : ℕ × ℕ) : ℕ :=
  (2 * nearEightGapDen - nearEightGapNum) * R.2 - R.1 * nearEightGapDen

/-- Necessary condition for a short tail of at most k weights at the floor p. -/
def nearEightLargeMayFillGap (R : ℕ × ℕ) (k p : ℕ) : Bool :=
  decide ((2 * nearEightGapDen - nearEightGapNum) * R.2 * p ^ k <
    R.1 * nearEightGapDen * (p + 1) ^ k)

theorem near_eight_large_may_fill_gap {R : ℕ × ℕ} {k p : ℕ}
    (hB : 0 < R.2) (hp : 0 < p)
    (hRatio : 2 - (R.1 : ℚ) / R.2 * W p ^ k <
      (nearEightGapNum : ℚ) / nearEightGapDen) :
    nearEightLargeMayFillGap R k p = true := by
  have hBQ : (0 : ℚ) < R.2 := by exact_mod_cast hB
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hLQ : (0 : ℚ) < nearEightGapDen := by decide
  have hW : W p = ((p : ℚ) + 1) / p := by
    unfold W
    field_simp
  have hConst : (2 : ℚ) - (nearEightGapNum : ℚ) / nearEightGapDen =
      ((2 * nearEightGapDen - nearEightGapNum : ℕ) : ℚ) / nearEightGapDen := by decide +kernel
  have hLt : (2 : ℚ) - (nearEightGapNum : ℚ) / nearEightGapDen <
      (R.1 : ℚ) / R.2 * W p ^ k := by linarith only [hRatio]
  rw [hConst, hW, div_pow, div_mul_div_comm] at hLt
  have hCross := (div_lt_div_iff₀ hLQ (mul_pos hBQ (pow_pos hpQ k))).mp hLt
  exact decide_eq_true (by
    exact_mod_cast (show ((2 * nearEightGapDen - nearEightGapNum : ℕ) : ℚ) *
      (R.2 : ℚ) * (p : ℚ) ^ k < (R.1 : ℚ) * (nearEightGapDen : ℚ) * ((p : ℚ) + 1) ^ k by
      calc
        _ = ((2 * nearEightGapDen - nearEightGapNum : ℕ) : ℚ) * ((R.2 : ℚ) * (p : ℚ) ^ k) := by ring
        _ < ((R.1 : ℚ) * ((p : ℚ) + 1) ^ k) * (nearEightGapDen : ℚ) := hCross
        _ = _ := by ring))

/-- The quadratic order bound admits every eighth prime that can fill the gap. -/
def nearEightLargeEighthHi (R : ℕ × ℕ) (cap : ℕ) : ℕ :=
  let D := nearEightPrefixGap R
  if D = 0 then cap else min cap (2 * R.1 * nearEightGapDen / D + 1)

theorem near_eight_large_eighth_le_hi {R : ℕ × ℕ} {cap w : ℕ}
    (hw : 0 < w) (hCap : w ≤ cap) (hFill : nearEightLargeMayFillGap R 2 w = true) :
    w ≤ nearEightLargeEighthHi R cap := by
  let P := R.1 * nearEightGapDen
  let D := nearEightPrefixGap R
  change w ≤ if D = 0 then cap else min cap (2 * R.1 * nearEightGapDen / D + 1)
  by_cases hD : D = 0
  · simp [hD, hCap]
  rw [if_neg hD]
  refine le_min hCap ?_
  rw [Nat.mul_assoc 2 R.1 nearEightGapDen]
  change w ≤ 2 * P / D + 1
  have hDPos : 0 < D := Nat.pos_of_ne_zero hD
  have hPD : P + D = (2 * nearEightGapDen - nearEightGapNum) * R.2 := by
    dsimp only [D, nearEightPrefixGap]
    rw [Nat.add_comm]
    exact Nat.sub_add_cancel (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp hDPos))
  have hIneq := of_decide_eq_true hFill
  change (2 * nearEightGapDen - nearEightGapNum) * R.2 * w ^ 2 < P * (w + 1) ^ 2 at hIneq
  rw [← hPD, Nat.add_mul, show P * (w + 1) ^ 2 = P * w ^ 2 + P * (2 * w + 1) by ring] at hIneq
  have hSquare : D * w ^ 2 < P * (2 * w + 1) := by omega
  by_contra! hTooLarge
  have hDiv : 2 * P / D < w - 1 := by omega
  have hTimes : 2 * P < (w - 1) * D := (Nat.div_lt_iff_lt_mul hDPos).mp hDiv
  have hLarge : 2 * P + D < w * D := by
    have hSplit := congrArg (fun z => z * D) (Nat.sub_add_cancel (show 1 ≤ w by omega))
    rw [Nat.add_mul, Nat.one_mul] at hSplit
    omega
  have hMul := Nat.mul_lt_mul_of_pos_right hLarge hw
  have hWP : P ≤ D * w := by
    rw [Nat.mul_comm D w]
    omega
  have hBound : P * (2 * w + 1) ≤ (2 * P + D) * w := calc
    _ = 2 * P * w + P := by ring
    _ ≤ 2 * P * w + D * w := Nat.add_le_add_left hWP _
    _ = _ := by rw [Nat.add_mul]
  have hImpossible : D * w ^ 2 < D * w ^ 2 := by
    calc
      _ < P * (2 * w + 1) := hSquare
      _ ≤ (2 * P + D) * w := hBound
      _ < (w * D) * w := hMul
      _ = _ := by ring
  exact (lt_irrefl _ hImpossible)

private def nearEightNinthCap : ℕ := 3 * 10 ^ 37 + 7

def nearEightLargeNinthHi (R : ℕ × ℕ) : ℕ :=
  let D := nearEightPrefixGap R
  if D = 0 then nearEightNinthCap - 1
  else min (nearEightNinthCap - 1) (R.1 * nearEightGapDen / D)

/-- The ninth catalogue contributes no point to the exact interval. -/
def nearEightLargeNinthWindowClear (R : ℕ × ℕ) (w : ℕ) : Bool :=
  (coreTreeWindow nearNinePrimeTree (max w (lowerThreshold R)) (nearEightLargeNinthHi R)).isEmpty

theorem near_eight_large_ninth_window_false {R : ℕ × ℕ} {w z : ℕ}
    (hClear : nearEightLargeNinthWindowClear R w = true)
    (hzTree : z ∈ nearNinePrimeTree.toList) (hwz : w < z)
    (hzLower : lowerThreshold R < z) (hzUpper : z < 3 * 10 ^ 37 + 7)
    (hFill : nearEightLargeMayFillGap R 1 z = true) : False := by
  let P := R.1 * nearEightGapDen
  let D := nearEightPrefixGap R
  have hCap : z ≤ nearEightNinthCap - 1 := Nat.le_sub_one_of_lt hzUpper
  have hHi : z ≤ nearEightLargeNinthHi R := by
    dsimp only [nearEightLargeNinthHi]
    split
    next => exact hCap
    next hD =>
      refine le_min hCap ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hD)).mpr ?_)
      have hPD : P + D = (2 * nearEightGapDen - nearEightGapNum) * R.2 := by
        dsimp only [D, nearEightPrefixGap]
        rw [Nat.add_comm]
        exact Nat.sub_add_cancel (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp (Nat.pos_of_ne_zero hD)))
      have hIneq := of_decide_eq_true hFill
      change (2 * nearEightGapDen - nearEightGapNum) * R.2 * z ^ 1 < P * (z + 1) ^ 1 at hIneq
      rw [pow_one, pow_one, ← hPD, Nat.add_mul, Nat.mul_add, Nat.mul_one] at hIneq
      change z * D ≤ P
      rw [Nat.mul_comm z D]
      omega
  have hMem := mem_core_tree_window near_nine_prime_tree_valid hzTree (max_lt_iff.mpr ⟨hwz, hzLower⟩) hHi
  unfold nearEightLargeNinthWindowClear at hClear
  rw [List.isEmpty_iff.mp hClear] at hMem
  exact List.not_mem_nil hMem

#print axioms near_eight_large_may_fill_gap
#print axioms near_eight_large_eighth_le_hi
#print axioms near_eight_large_ninth_window_false

end OMA.Erdos1052Z11NearEightLargeWindows
