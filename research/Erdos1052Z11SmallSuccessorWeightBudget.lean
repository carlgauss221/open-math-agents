import Erdos1052Z11RefinedFiveLargeValuationBounds

namespace OMA.Erdos1052Z11SmallSuccessorWeightBudget

open scoped BigOperators

set_option exponentiation.threshold 4000

/-- A product and cardinality bound control the sum of valuations of successors. -/
theorem successor_weight_sum_le_of_product {U : Finset ℕ} {k M a w : ℕ}
    (hCard : U.card ≤ k) (hPos : ∀ p ∈ U, 0 < p) (hProd : (∏ p ∈ U, p) ≤ M)
    (ha : 1 < a) (hCut : (2 : ℕ) ^ k * M < a ^ (w + 1)) :
    (∑ p ∈ U, padicValNat a (p + 1)) ≤ w := by
  have hSuccessors : (∏ p ∈ U, (p + 1)) ≤ 2 ^ k * M := calc
    _ ≤ ∏ p ∈ U, 2 * p :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => by
        have hpPos := hPos p hp
        omega
    _ = 2 ^ U.card * ∏ p ∈ U, p := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two hCard) hProd
  have hDvd : a ^ (∑ p ∈ U, padicValNat a (p + 1)) ∣ ∏ p ∈ U, (p + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_padicValNat_dvd
  have hPower := (Nat.le_of_dvd (Finset.prod_pos fun p _ => Nat.succ_pos p) hDvd).trans hSuccessors
  exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right ha).mp (hPower.trans_lt hCut))

theorem far_small_successor_weight_le {U : Finset ℕ} (hCard : U.card ≤ 13)
    (hPos : ∀ p ∈ U, 0 < p) (hProd : (∏ p ∈ U, p) ≤ 10 ^ 421) :
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1411 :=
  successor_weight_sum_le_of_product hCard hPos hProd (by decide) (by decide +kernel)

theorem near_small_successor_weight_le {U : Finset ℕ} (hCard : U.card ≤ 13)
    (hPos : ∀ p ∈ U, 0 < p) (hProd : (∏ p ∈ U, p) ≤ 10 ^ 442) :
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1481 :=
  successor_weight_sum_le_of_product hCard hPos hProd (by decide) (by decide +kernel)

#print axioms successor_weight_sum_le_of_product
#print axioms far_small_successor_weight_le
#print axioms near_small_successor_weight_le

end OMA.Erdos1052Z11SmallSuccessorWeightBudget
