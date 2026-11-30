import Erdos1052Z11TenPrefixArithmetic
import Erdos1052Z11TenPrefixRanges
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EightGapArithmetic

open OMA.Erdos1052Z11TenPrefixProducts (extendProducts tenPrefixFeasible)
open OMA.Erdos1052Z11TenPrefixArithmetic (ten_prefix_feasible_of_ratios)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts)
open private W weight_one from Erdos1052Z11Without240283
open private seedNum seedDen weight_ratio from Erdos1052Z11FifthPrefixGapSieve
open private seed_ratio_eq ratio_lt_two_iff from Erdos1052Z11TenPrefixArithmetic
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private pow_linear from Erdos1052Z11TenPrefixRanges

set_option exponentiation.threshold 512

def eightGap : ℚ := 2 - 6 / (10 : ℚ) ^ 28

private def gapDen : ℕ := 10 ^ 28
private def gapNum : ℕ := 2 * gapDen - 6

def gapNumerator (R : ℕ × ℕ) : ℕ := gapDen * seedNum * R.1
def gapDenominator (R : ℕ × ℕ) : ℕ := gapNum * seedDen * R.2

def gapRatio (R : ℕ × ℕ) : ℚ := (R.1 : ℚ) / R.2

theorem core_den_pos (b : ℕ) : 0 < (coreProducts b).2 := by
  unfold coreProducts
  split <;> decide +kernel

theorem next_den_pos {R : ℕ × ℕ} {x : ℕ} (hR : 0 < R.2) (hx : 0 < x) :
    0 < (extendProducts R x).2 := Nat.mul_pos hR hx

theorem gap_ratio_extend {R : ℕ × ℕ} {x : ℕ} (hx : 0 < x) :
    gapRatio (extendProducts R x) = gapRatio R * W x := by
  rw [weight_ratio hx, gapRatio, gapRatio, div_mul_div_comm]
  simp only [extendProducts, Nat.cast_mul]

theorem raw_lt_of_extend {R : ℕ × ℕ} {x : ℕ} (hx : 0 < x)
    (hNext : gapRatio (extendProducts R x) < 2) : gapRatio R < 2 := by
  rw [gap_ratio_extend hx] at hNext
  exact (le_mul_of_one_le_right (by unfold gapRatio; positivity) (weight_one x)).trans_lt hNext

theorem nat_raw_lt {R : ℕ × ℕ} (hD : 0 < R.2) (h : gapRatio R < 2) : R.1 < 2 * R.2 :=
  (ratio_lt_two_iff hD).mp h

theorem near_of_next {R : ℕ × ℕ} {x y k : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (hNext : eightGap ≤ seedRatio 382 78 * gapRatio (extendProducts R y) * W y ^ k) :
    eightGap ≤ seedRatio 382 78 * gapRatio R * W x ^ (k + 1) := by
  rw [gap_ratio_extend (hx.trans_le hxy)] at hNext
  have hCompare := pow_le_pow_left₀ (zero_le_one.trans (weight_one y))
    (weight_antitone_of_pos hx hxy) (k + 1)
  have hNext' : eightGap ≤ seedRatio 382 78 * gapRatio R * W y ^ (k + 1) := by
    simpa only [pow_succ', mul_assoc] using hNext
  exact hNext'.trans (mul_le_mul_of_nonneg_left hCompare
    (mul_nonneg (seedRatio_nonneg _ _) (by unfold gapRatio; positivity)))

private theorem eight_gap_eq : eightGap = (gapNum : ℚ) / gapDen := by
  decide +kernel

theorem cross_of_near {R : ℕ × ℕ} {x k : ℕ} (hD : 0 < R.2) (hx : 0 < x)
    (hNear : eightGap ≤ seedRatio 382 78 * gapRatio R * W x ^ k) :
    gapDenominator R * x ^ k ≤ gapNumerator R * (x + 1) ^ k := by
  have hSeed : (0 : ℚ) < seedDen := by decide
  have hGap : (0 : ℚ) < gapDen := by decide
  have hB : (0 : ℚ) < R.2 := by exact_mod_cast hD
  have hX : (0 : ℚ) < x := by exact_mod_cast hx
  rw [eight_gap_eq, seed_ratio_eq, gapRatio, weight_ratio hx, div_pow, div_mul_div_comm,
    div_mul_div_comm, div_le_div_iff₀ hGap (mul_pos (mul_pos hSeed hB) (pow_pos hX _))] at hNear
  unfold gapDenominator gapNumerator
  exact_mod_cast (show (gapNum : ℚ) * seedDen * R.2 * (x : ℚ) ^ k ≤
    (gapDen : ℚ) * seedNum * R.1 * ((x : ℚ) + 1) ^ k from
    by simpa only [mul_assoc, mul_left_comm, mul_comm, Nat.cast_add, Nat.cast_one] using hNear)

theorem ten_feasible_of_near {R : ℕ × ℕ} {x k : ℕ} (hD : 0 < R.2) (hx : 0 < x)
    (hxCap : x ≤ 220000000000000000000000000) (hRaw : gapRatio R < 2)
    (hNear : eightGap ≤ seedRatio 382 78 * gapRatio R * W x ^ k) :
    tenPrefixFeasible R x (k + 2) := by
  apply ten_prefix_feasible_of_ratios hD hx hRaw
  let L : ℕ := 220000000000000000000000000
  have hCap : 2 ≤ eightGap * W L ^ 2 := by decide +kernel
  have hGapPos : 0 ≤ eightGap := by decide +kernel
  have hCompare := pow_le_pow_left₀ (zero_le_one.trans (weight_one L))
    (weight_antitone_of_pos hx hxCap) 2
  calc
    2 ≤ eightGap * W L ^ 2 := hCap
    _ ≤ eightGap * W x ^ 2 := mul_le_mul_of_nonneg_left hCompare hGapPos
    _ ≤ (seedRatio 382 78 * gapRatio R * W x ^ k) * W x ^ 2 :=
      mul_le_mul_of_nonneg_right hNear (by positivity)
    _ = seedRatio 382 78 * gapRatio R * W x ^ (k + 2) := by rw [pow_add, mul_assoc]

/-- Bound the next prime using the deficit before its weight was appended. -/
def nearUpper (R : ℕ × ℕ) (n cap : ℕ) : ℕ :=
  let C := gapDenominator R
  let N := gapNumerator R
  if N < C then min cap (n * C / (C - N)) else cap

theorem le_near_upper {R : ℕ × ℕ} {x k cap : ℕ} (hx : 0 < x) (hxCap : x ≤ cap)
    (hNear : gapDenominator (extendProducts R x) * x ^ k ≤
      gapNumerator (extendProducts R x) * (x + 1) ^ k) :
    x ≤ nearUpper R (k + 1) cap := by
  unfold nearUpper
  dsimp only
  split
  · rename_i hDiff
    let C := gapDenominator R
    let N := gapNumerator R
    change N < C at hDiff
    have hD : 0 < C - N := Nat.sub_pos_of_lt hDiff
    apply le_min hxCap
    apply (Nat.le_div_iff_mul_le hD).mpr
    change x * (C - N) ≤ (k + 1) * C
    by_cases hSmall : x ≤ k + 1
    · exact (Nat.mul_le_mul_left x (Nat.sub_le C N)).trans (Nat.mul_le_mul_right C hSmall)
    · have hBig : k + 1 ≤ x := (lt_of_not_ge hSmall).le
      have hWeight : C * x ^ (k + 1) ≤ N * (x + 1) ^ (k + 1) := by
        simpa only [C, N, gapDenominator, gapNumerator, extendProducts, pow_succ,
          Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hNear
      have hMul : ((x - (k + 1)) * C) * x ^ (k + 1) ≤ (x * N) * x ^ (k + 1) := by
        calc
          ((x - (k + 1)) * C) * x ^ (k + 1) =
              (x - (k + 1)) * (C * x ^ (k + 1)) := by rw [Nat.mul_assoc]
          _ ≤ (x - (k + 1)) * (N * (x + 1) ^ (k + 1)) := Nat.mul_le_mul_left _ hWeight
          _ = N * ((x - (k + 1)) * (x + 1) ^ (k + 1)) := by ac_rfl
          _ ≤ N * x ^ (k + 1 + 1) := Nat.mul_le_mul_left _ (pow_linear x (k + 1) hBig)
          _ = (x * N) * x ^ (k + 1) := by rw [pow_succ]; ac_rfl
      have hCancel : (x - (k + 1)) * C ≤ x * N :=
        Nat.le_of_mul_le_mul_right hMul (pow_pos hx _)
      have hSplit : x * C = (x - (k + 1)) * C + (k + 1) * C := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hBig]
      have hSplit' : x * C = x * (C - N) + x * N := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hDiff.le]
      omega
  · exact hxCap

theorem gap_of_cross {R : ℕ × ℕ} (hD : 0 < R.2)
    (h : gapNumerator R ≤ gapDenominator R) :
    seedRatio 382 78 * gapRatio R ≤ eightGap := by
  have hSeed : (0 : ℚ) < seedDen := by decide
  have hGap : (0 : ℚ) < gapDen := by decide
  have hB : (0 : ℚ) < R.2 := by exact_mod_cast hD
  rw [eight_gap_eq, seed_ratio_eq, gapRatio, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hSeed hB) hGap]
  exact_mod_cast (show (seedNum : ℚ) * R.1 * gapDen ≤ (gapNum : ℚ) * (seedDen * (R.2 : ℚ)) from
    by
      have h' : (gapDen : ℚ) * seedNum * R.1 ≤ (gapNum : ℚ) * seedDen * R.2 := by
        exact_mod_cast h
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h')

end OMA.Erdos1052Z11EightGapArithmetic
