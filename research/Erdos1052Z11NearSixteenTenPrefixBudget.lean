import Erdos1052Z11LargeNonseedAtFourteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenTenPrefixBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

private theorem close_prime_bounds : ∀ c ∈ closePrimes,
    c ≤ 41 * 10 ^ 18 ∧ padicValNat 2 (c + 1) = 30 := by
  decide +kernel

set_option exponentiation.threshold 266 in
/-- The ten small primes in the near sixteen-exterior profiles satisfy uniform size and valuation bounds. -/
theorem near_sixteen_ten_prefix_budget {c p q r s t u v w z : ℕ}
    (hDistinct : ([c, p, q, r, s, t, u, v, w, z] : List ℕ).Nodup)
    (hc : c ∈ closePrimes) (hp : p < 1379 * 10 ^ 18) (hq : q < 2665 * 10 ^ 19)
    (hr : r < 1299 * 10 ^ 20) (hs : s < 1251 * 10 ^ 22) (ht : t < 2431 * 10 ^ 23)
    (hu : u < 641 * 10 ^ 26) (hv : v < 1191 * 10 ^ 27) (hw : w < 301 * 10 ^ 29)
    (hz : z < 7 * 10 ^ 37 + 15) :
    let U := ([c, p, q, r, s, t, u, v, w, z] : List ℕ).toFinset
    U.card = 10 ∧ (∀ a ∈ U, a < 10 ^ 39) ∧
      (∑ a ∈ U, padicValNat 2 (a + 1)) ≤ 843 ∧ (∏ a ∈ U, a) ≤ 10 ^ 266 := by
  obtain ⟨hcUpper, hcVal⟩ := close_prime_bounds c hc
  refine ⟨List.toFinset_card_of_nodup hDistinct, ?_, ?_, ?_⟩
  · intro a ha
    have hMem := List.mem_toFinset.mp ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcUpper.trans_lt (by decide)
    · exact hp.trans_le (by decide)
    · exact hq.trans_le (by decide)
    · exact hr.trans_le (by decide)
    · exact hs.trans_le (by decide)
    · exact ht.trans_le (by decide)
    · exact hu.trans_le (by decide)
    · exact hv.trans_le (by decide)
    · exact hw.trans_le (by decide)
    · exact hz.trans_le (by decide)
  · have hpVal := binary_weight_le_of_bound (k := 70) hp (by decide)
    have hqVal := binary_weight_le_of_bound (k := 74) hq (by decide)
    have hrVal := binary_weight_le_of_bound (k := 76) hr (by decide)
    have hsVal := binary_weight_le_of_bound (k := 83) hs (by decide)
    have htVal := binary_weight_le_of_bound (k := 87) ht (by decide)
    have huVal := binary_weight_le_of_bound (k := 95) hu (by decide)
    have hvVal := binary_weight_le_of_bound (k := 99) hv (by decide)
    have hwVal := binary_weight_le_of_bound (k := 104) hw (by decide)
    have hzVal := binary_weight_le_of_bound (k := 125) hz (by decide)
    rw [List.sum_toFinset _ hDistinct]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcVal]
    exact Nat.add_le_add_left
      (Nat.add_le_add hpVal (Nat.add_le_add hqVal (Nat.add_le_add hrVal (Nat.add_le_add hsVal
        (Nat.add_le_add htVal (Nat.add_le_add huVal (Nat.add_le_add hvVal (Nat.add_le_add hwVal hzVal)))))))) 30
  · rw [List.prod_toFinset _ hDistinct]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc
      _ ≤ 41 * 10 ^ 18 * ((1379 * 10 ^ 18) * ((2665 * 10 ^ 19) * ((1299 * 10 ^ 20) *
          ((1251 * 10 ^ 22) * ((2431 * 10 ^ 23) * ((641 * 10 ^ 26) * ((1191 * 10 ^ 27) *
            ((301 * 10 ^ 29) * (7 * 10 ^ 37 + 15))))))))) :=
        Nat.mul_le_mul hcUpper (Nat.mul_le_mul hp.le (Nat.mul_le_mul hq.le (Nat.mul_le_mul hr.le
          (Nat.mul_le_mul hs.le (Nat.mul_le_mul ht.le (Nat.mul_le_mul hu.le
            (Nat.mul_le_mul hv.le (Nat.mul_le_mul hw.le hz.le))))))))
      _ ≤ 10 ^ 266 := by decide +kernel

#print axioms near_sixteen_ten_prefix_budget

end OMA.Erdos1052Z11NearSixteenTenPrefixBudget
