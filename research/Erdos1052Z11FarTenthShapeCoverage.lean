import Erdos1052Z11FarTenthShapeData
import Erdos1052Z11FarNineCatalogData
import Mathlib.Data.Nat.Log

namespace OMA.Erdos1052Z11FarTenthShapeCatalog

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)

/-- Enumerate only those powers of two for which the successor can fit. -/
def farTenthShapeCandidates (M : ℕ) : List ℕ :=
  if 2 * M > farTenthShapeLimit then [] else
    (List.range 31).flatMap fun j =>
      let base := 11 ^ j * M
      (List.range (farTenthShapeLimit / base).log2).filterMap fun i =>
        let x := 2 ^ (i + 1) * base - 1
        if farTenthShapeFloor ≤ x ∧ x < farTenthShapeLimit then some x else none

theorem far_tenth_shape_candidate_mem {x a j M : ℕ}
    (hxLo : farTenthShapeFloor ≤ x) (hxHi : x < farTenthShapeLimit)
    (ha : 1 ≤ a) (hj : j ≤ 30) (hShape : x + 1 = 2 ^ a * 11 ^ j * M) :
    x ∈ farTenthShapeCandidates M := by
  let base := 11 ^ j * M
  have hPower : x + 1 = 2 ^ a * base := by simpa only [base, Nat.mul_assoc] using hShape
  have hBase : 0 < base := Nat.pos_of_ne_zero (fun h => by
    rw [h, Nat.mul_zero] at hPower
    omega)
  have hBaseLo : M ≤ base := by
    dsimp [base]
    exact Nat.le_mul_of_pos_left M (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
  have hTwo : 2 ≤ (2 : ℕ) ^ a := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hMul : 2 * M ≤ farTenthShapeLimit :=
    (Nat.mul_le_mul hTwo hBaseLo).trans (hPower ▸ Nat.succ_le_of_lt hxHi)
  have hPowCap : 2 ^ a ≤ farTenthShapeLimit / base :=
    (Nat.le_div_iff_mul_le hBase).mpr (hPower ▸ Nat.succ_le_of_lt hxHi)
  have hCapPos : 0 < farTenthShapeLimit / base :=
    (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hPowCap
  have hUpper : a ≤ (farTenthShapeLimit / base).log2 :=
    (Nat.le_log2 hCapPos.ne').mpr hPowCap
  unfold farTenthShapeCandidates
  rw [if_neg (Nat.not_lt_of_ge hMul)]
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨a - 1, List.mem_range.mpr (show a - 1 < (farTenthShapeLimit / base).log2 by omega), ?_⟩
  have hRawEq : 2 ^ (a - 1 + 1) * (11 ^ j * M) - 1 = x := by
    rw [Nat.sub_add_cancel ha, ← Nat.mul_assoc, ← hShape, Nat.add_sub_cancel]
  simp only [hRawEq, if_pos (And.intro hxLo hxHi)]

def farTenthMultiplierCheck (M : ℕ) : Bool :=
  (farTenthShapeCandidates M).all farTenthShapeTree.contains

def farTenthSourceCheck (d : ℕ) : Bool :=
  farTwoFreeMultiplierList.all fun k => farTenthMultiplierCheck (d * k)

/-- Check a bounded part of either input table. -/
def farTenthShapeSliceCheck (test : ℕ → Bool) (xs : List ℕ) (start count : ℕ) : Bool :=
  ((xs.drop start).take count).all test

theorem far_tenth_multiplier_check_sound {M x : ℕ} (h : farTenthMultiplierCheck M = true)
    (hx : x ∈ farTenthShapeCandidates M) : x ∈ farTenthShapeList :=
  CoreTree.mem_of_contains (List.all_eq_true.mp h x hx)

theorem far_tenth_shape_slice_check_append {test : ℕ → Bool} {xs : List ℕ} {start n m : ℕ}
    (hFirst : farTenthShapeSliceCheck test xs start n = true)
    (hSecond : farTenthShapeSliceCheck test xs (start + n) m = true) :
    farTenthShapeSliceCheck test xs start (n + m) = true := by
  unfold farTenthShapeSliceCheck at *
  rw [List.take_add, List.all_append, List.drop_drop, hFirst, hSecond]
  rfl

theorem far_tenth_shape_slice_check_full {test : ℕ → Bool} {xs : List ℕ} {n : ℕ}
    (hLen : xs.length = n) (hCheck : farTenthShapeSliceCheck test xs 0 n = true) :
    xs.all test = true := by
  simpa only [farTenthShapeSliceCheck, List.drop_zero, ← hLen, List.take_length] using hCheck

end OMA.Erdos1052Z11FarTenthShapeCatalog
