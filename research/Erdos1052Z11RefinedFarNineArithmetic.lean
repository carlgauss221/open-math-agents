import Erdos1052Z11FarFourteenCompositeTenthBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11RefinedFarNineArithmetic

open scoped BigOperators
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open private nine_prefix_product_bound from Erdos1052Z11FarFourteenCompositeTenthBound
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxHeartbeats 2800000
set_option maxRecDepth 13000

/-- The refined nine-prime prefix has bounded product and total binary successor valuation. -/
theorem refined_far_nine_product_and_weight {b p q r s t u v w y : ℕ}
    (hPair : (p, q) ∈ weightedSecondPairs b)
    (hsList : s ∈ shortFourthCandidates b)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (htu : t < u) (huv : u < v) (hvw : v < w) (hwy : w < y)
    (htHi : t < 134000000000000000000000) (huHi : u < 2340000000000000000000000)
    (hvHi : v < 134000000000000000000000000) (hwHi : w < 1000000000000000000000000000)
    (hyHi : y < 13400000000000000000000000000) :
    let W9 : Finset ℕ := {y, w, v, u, t, s, r, q, p}
    (∏ x ∈ W9, x) ≤ 7 * 10 ^ 213 ∧ (∑ x ∈ W9, padicValNat 2 (x + 1)) ≤ 708 := by
  let xs := [y, w, v, u, t, s, r, q, p]
  have hDistinct : xs.Nodup := by
    simp [xs]
    omega
  have hSet : xs.toFinset = ({y, w, v, u, t, s, r, q, p} : Finset ℕ) := by
    ext x
    simp [xs]
  have hsHi : s < 4700000000000000000000 := (Finset.mem_filter.mp hsList).2.2
  have hrHi := hrs.trans hsHi
  obtain ⟨hpHi, hqHi⟩ := (Finset.mem_filter.mp hPair).2
  dsimp only
  rw [← hSet]
  constructor
  · rw [List.prod_toFinset _ hDistinct]
    simpa only [xs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
      using nine_prefix_product_bound hpHi hqHi hrHi hsHi htHi huHi hvHi hwHi hyHi
  · rw [List.sum_toFinset _ hDistinct]
    simp only [xs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hsCap : (4700000000000000000000 : ℕ) < 2 ^ (71 + 1) := by decide +kernel
    have hVs := binary_weight_le_of_bound hsHi hsCap
    have hVr := binary_weight_le_of_bound hrHi hsCap
    have hVq := binary_weight_le_of_bound (hqr.trans hrHi) hsCap
    have hVp := binary_weight_le_of_bound (hpq.trans (hqr.trans hrHi)) hsCap
    have hVt := binary_weight_le_of_bound htHi (k := 76) (by decide +kernel)
    have hVu := binary_weight_le_of_bound huHi (k := 80) (by decide +kernel)
    have hVv := binary_weight_le_of_bound hvHi (k := 86) (by decide +kernel)
    have hVw := binary_weight_le_of_bound hwHi (k := 89) (by decide +kernel)
    have hVy := binary_weight_le_of_bound hyHi (k := 93) (by decide +kernel)
    omega

end OMA.Erdos1052Z11RefinedFarNineArithmetic
