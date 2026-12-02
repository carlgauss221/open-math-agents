import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11NearLastSmallCoefficientPairs

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- The possible two- and eleven-exponents after allowing for k earlier
exterior factors at the exterior floor. -/
def nearLastSmallCoefficientPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 149).product (Finset.range 43)).filter fun p =>
    2 ^ p.1 * 11 ^ p.2 * (25364273089539473407 : ℕ) ^ k ≤ 10 ^ 45 - 35

theorem mem_near_last_small_coefficient_pairs_of_bound {a j k : ℕ}
    (ha : 0 < a)
    (h : (2 : ℕ) ^ a * 11 ^ j * 25364273089539473407 ^ k ≤ 10 ^ 45 - 35) :
    (a, j) ∈ nearLastSmallCoefficientPairs k := by
  have hFloorPos : 0 < (25364273089539473407 : ℕ) ^ k := Nat.pow_pos (by decide)
  have hCoefficient : (2 : ℕ) ^ a * 11 ^ j ≤ 10 ^ 45 - 35 :=
    (Nat.le_mul_of_pos_right _ hFloorPos).trans h
  have haHi : a ≤ 149 := by
    by_contra! hLarge
    have hPower : (2 : ℕ) ^ 150 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hLarge
    have hProduct : (2 : ℕ) ^ a ≤ 2 ^ a * 11 ^ j :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (by decide +kernel : (10 : ℕ) ^ 45 - 35 < 2 ^ 150).not_ge
      (hPower.trans (hProduct.trans hCoefficient))
  have hjHi : j < 43 := by
    by_contra! hLarge
    have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right Nat.zero_lt_two ha
    have hPower : (11 : ℕ) ^ 43 ≤ 11 ^ j := Nat.pow_le_pow_right (by decide) hLarge
    exact (by decide +kernel : (10 : ℕ) ^ 45 - 35 < 2 * 11 ^ 43).not_ge
      ((Nat.mul_le_mul hTwo hPower).trans hCoefficient)
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, haHi⟩, Finset.mem_range.mpr hjHi⟩, h⟩

theorem near_last_small_coefficient_pair_counts :
    (nearLastSmallCoefficientPairs 0).card = 3284 ∧
      (nearLastSmallCoefficientPairs 1).card = 1076 ∧
      (nearLastSmallCoefficientPairs 2).card = 69 := by
  decide +kernel

def nearLastSmallTwoParentMaxA : ℕ → ℕ
  | 0 => 20
  | 1 => 17
  | 2 => 13
  | 3 => 10
  | 4 => 6
  | 5 => 3
  | _ => 0

/-- For two earlier factors the six maxima are attained in the coefficient list. -/
theorem near_last_small_two_parent_coefficient_maxima :
    (∀ p ∈ nearLastSmallCoefficientPairs 2, p.2 < 6 ∧ p.1 ≤ nearLastSmallTwoParentMaxA p.2) ∧
    (∀ j ∈ Finset.range 6, (nearLastSmallTwoParentMaxA j, j) ∈ nearLastSmallCoefficientPairs 2) := by
  decide +kernel

/-- The coefficient pairs whose exponents have odd sum. -/
def nearLastSmallParityCoefficientPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  (nearLastSmallCoefficientPairs k).filter fun p => (p.1 + p.2) % 2 = 1

theorem near_last_small_parity_coefficient_pair_counts :
    (nearLastSmallParityCoefficientPairs 0).card = 1642 ∧
      (nearLastSmallParityCoefficientPairs 1).card = 538 ∧
      (nearLastSmallParityCoefficientPairs 2).card = 34 := by
  decide +kernel

def nearLastSmallTwoParentParityMaxA : ℕ → ℕ
  | 0 => 19
  | 1 => 16
  | 2 => 13
  | 3 => 10
  | 4 => 5
  | 5 => 2
  | _ => 0

/-- The two-parent maxima after applying the parity restriction. -/
theorem near_last_small_two_parent_parity_coefficient_maxima :
    (∀ p ∈ nearLastSmallParityCoefficientPairs 2,
      p.2 < 6 ∧ p.1 ≤ nearLastSmallTwoParentParityMaxA p.2) ∧
    (∀ j ∈ Finset.range 6,
      (nearLastSmallTwoParentParityMaxA j, j) ∈ nearLastSmallParityCoefficientPairs 2) := by
  decide +kernel

#print axioms mem_near_last_small_coefficient_pairs_of_bound
#print axioms near_last_small_coefficient_pair_counts
#print axioms near_last_small_two_parent_coefficient_maxima
#print axioms near_last_small_parity_coefficient_pair_counts
#print axioms near_last_small_two_parent_parity_coefficient_maxima

end OMA.Erdos1052Z11NearLastSmallCoefficientPairs
