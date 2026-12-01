import Erdos1052Z11NearEightLargeWindows
import Erdos1052Z11NearExactTenPrefixCuts
import Erdos1052Z11EightExteriorSixGapSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEightLargeGapGuards

open OMA.Erdos1052Z11NearEightLargeWindows
  (nearEightGapNum nearEightGapDen nearEightLargeMayFillGap near_eight_large_may_fill_gap)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open private ratio_weight from Erdos1052Z11EightExteriorSixGapSieve
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

private theorem folded_ratio {R : ℕ × ℕ} {xs : List ℕ}
    (hPos : ∀ p ∈ xs, 0 < p) :
    let A := xs.foldl extendProducts R
    (A.1 : ℚ) / A.2 = ((R.1 : ℚ) / R.2) * (xs.map W).prod := by
  induction xs generalizing R with
  | nil => simp
  | cons x xs ih =>
    change (((xs.foldl extendProducts (extendProducts R x)).1 : ℚ) /
      (xs.foldl extendProducts (extendProducts R x)).2) =
      ((R.1 : ℚ) / R.2) * (W x * (xs.map W).prod)
    rw [ih (fun p hp => hPos p (List.mem_cons_of_mem _ hp))]
    change ((R.1 * (x + 1) : ℕ) : ℚ) / ((R.2 * x : ℕ) : ℚ) * (xs.map W).prod =
      ((R.1 : ℚ) / R.2) * (W x * (xs.map W).prod)
    rw [← ratio_weight (hPos x (List.mem_cons_self ..)), mul_assoc]

private theorem suffix_weight_le {x : ℕ} {xs : List ℕ} (hx : 0 < x)
    (hFloor : ∀ p ∈ xs, x ≤ p) : (xs.map W).prod ≤ W x ^ xs.length := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact mul_le_mul (weight_antitone_of_pos hx (hFloor p (List.mem_cons_self ..)))
      (ih (fun q hq => hFloor q (List.mem_cons_of_mem _ hq)))
      (List.prod_nonneg (fun a ha => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
        exact zero_le_one.trans (weight_one q))) (zero_le_one.trans (weight_one x))

/-- If the completed prefix is close to the target, each of its minimum
floors passes the integer abundance guard. -/
theorem near_eight_large_may_fill_gap_of_suffix {R : ℕ × ℕ} {x : ℕ} {xs : List ℕ}
    (hB : 0 < R.2) (hx : 0 < x) (hFloor : ∀ p ∈ xs, x ≤ p)
    (hGap : let A := xs.foldl extendProducts R
      2 - (A.1 : ℚ) / A.2 < (nearEightGapNum : ℚ) / nearEightGapDen) :
    nearEightLargeMayFillGap R xs.length x = true := by
  have hRatio := folded_ratio (R := R) (fun p hp => hx.trans_le (hFloor p hp))
  dsimp only at hGap hRatio
  rw [hRatio] at hGap
  exact near_eight_large_may_fill_gap hB hx
    ((sub_le_sub_left (mul_le_mul_of_nonneg_left (suffix_weight_le hx hFloor) (by positivity)) 2).trans_lt hGap)

theorem near_prefix_denominator_pos_of_append {b c : ℕ} {xs ys : List ℕ}
    (hPos : 0 < (nearPrefixProducts b c (xs ++ ys)).2) :
    0 < (nearPrefixProducts b c xs).2 := by
  unfold nearPrefixProducts at hPos ⊢
  rw [List.foldl_append] at hPos
  generalize List.foldl extendProducts (OMA.Erdos1052Z11NearFourBounds.nearProducts b c) xs = R at *
  induction ys generalizing R with
  | nil => exact hPos
  | cons y ys ih =>
    have hy : 0 < (extendProducts R y).2 := ih (extendProducts R y) hPos
    exact Nat.pos_of_ne_zero fun hz => by simp [extendProducts, hz] at hy

/-- The guards corresponding to all initial segments of an ordered list. -/
def NearEightLargeOrderedGuards (R : ℕ × ℕ) : List ℕ → Prop
  | [] => True
  | x :: xs => nearEightLargeMayFillGap R (xs.length + 1) x = true ∧
    NearEightLargeOrderedGuards (extendProducts R x) xs

theorem ordered_guards_of_gap {R : ℕ × ℕ} {xs : List ℕ}
    (hB : 0 < R.2) (hPos : ∀ p ∈ xs, 0 < p)
    (hOrder : xs.Pairwise (· < ·))
    (hGap : let A := xs.foldl extendProducts R
      2 - (A.1 : ℚ) / A.2 < (nearEightGapNum : ℚ) / nearEightGapDen) :
    NearEightLargeOrderedGuards R xs := by
  induction xs generalizing R with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hFirst, hTail⟩ := List.pairwise_cons.mp hOrder
    have hx := hPos x (List.mem_cons_self ..)
    have hFloor (p : ℕ) (hp : p ∈ x :: xs) : x ≤ p :=
      (List.mem_cons.mp hp).elim (fun hpEq => hpEq ▸ le_rfl) (fun hpTail => (hFirst p hpTail).le)
    exact ⟨near_eight_large_may_fill_gap_of_suffix hB hx hFloor hGap,
      ih (Nat.mul_pos hB hx) (fun p hp => hPos p (List.mem_cons_of_mem _ hp)) hTail hGap⟩

#print axioms near_eight_large_may_fill_gap_of_suffix
#print axioms ordered_guards_of_gap
#print axioms near_prefix_denominator_pos_of_append

end OMA.Erdos1052Z11NearEightLargeGapGuards
