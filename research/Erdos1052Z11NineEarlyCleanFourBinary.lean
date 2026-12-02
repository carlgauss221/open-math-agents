import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11NineEarlyCleanFourBinary

open scoped BigOperators

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 6000

private theorem joint_weight_cut :
    80 * (11 : ℕ) ^ 1002 * 10 ^ 508 < 2 ^ 5314 := by
  decide +kernel

/-- Two distinct low weights per block are incompatible with four binary
factors and the joint cofactor budget at binary valuation at least 5314. -/
theorem early_clean_four_binary_impossible {m : ℕ} {B Qp Qm : Finset ℕ} {cf j : ℕ → ℕ}
    (hmLo : 5314 ≤ m) (hBCard : B.card = 4)
    (hFive : (5 : ℕ) ∣ 2 ^ m + 1) (hProduct : (∏ p ∈ B, p) = (2 ^ m + 1) / 5)
    (hDisjoint : Disjoint Qp Qm) (hUnion : Qp ∪ Qm = B)
    (hCofactors : (∏ p ∈ B, cf p) ≤ 10 ^ 508)
    (hShape : ∀ p ∈ B, p + 1 = 2 * 11 ^ j p * cf p)
    (hPlusLow : ∃ p q, p ∈ Qp ∧ q ∈ Qp ∧ p ≠ q ∧ j p ≤ 3 ∧ j q ≤ 498)
    (hMinusLow : ∃ r s, r ∈ Qm ∧ s ∈ Qm ∧ r ≠ s ∧ j r ≤ 3 ∧ j s ≤ 498) : False := by
  obtain ⟨p, q, hpQ, hqQ, hpq, hpWeight, hqWeight⟩ := hPlusLow
  obtain ⟨r, s, hrQ, hsQ, hrs, hrWeight, hsWeight⟩ := hMinusLow
  have hPlusSub : ({p, q} : Finset ℕ) ⊆ Qp :=
    Finset.insert_subset hpQ (Finset.singleton_subset_iff.mpr hqQ)
  have hMinusSub : ({r, s} : Finset ℕ) ⊆ Qm :=
    Finset.insert_subset hrQ (Finset.singleton_subset_iff.mpr hsQ)
  have hPlusCard := Finset.card_le_card hPlusSub
  have hMinusCard := Finset.card_le_card hMinusSub
  rw [Finset.card_pair hpq] at hPlusCard
  rw [Finset.card_pair hrs] at hMinusCard
  have hSum : Qp.card + Qm.card = 4 := by
    rw [← Finset.card_union_of_disjoint hDisjoint, hUnion, hBCard]
  have hPlus : Qp = {p, q} :=
    (Finset.eq_of_subset_of_card_le hPlusSub (by rw [Finset.card_pair hpq]; omega)).symm
  have hMinus : Qm = {r, s} :=
    (Finset.eq_of_subset_of_card_le hMinusSub (by rw [Finset.card_pair hrs]; omega)).symm
  have hWeightSum : (∑ v ∈ B, j v) ≤ 1002 := by
    rw [← hUnion, Finset.sum_union hDisjoint, hPlus, hMinus,
      Finset.sum_pair hpq, Finset.sum_pair hrs]
    omega
  have hSuccessorProduct : (∏ v ∈ B, (v + 1)) =
      2 ^ B.card * 11 ^ (∑ v ∈ B, j v) * (∏ v ∈ B, cf v) := calc
    _ = ∏ v ∈ B, (2 * 11 ^ j v * cf v) := Finset.prod_congr rfl hShape
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  have hSuccessorBound : (∏ v ∈ B, (v + 1)) ≤ 16 * 11 ^ 1002 * 10 ^ 508 := by
    rw [hSuccessorProduct, hBCard, (by decide : (2 : ℕ) ^ 4 = 16)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hWeightSum))
      hCofactors
  have hRaw : 5 * (∏ v ∈ B, v) = 2 ^ m + 1 := by
    rw [hProduct]
    exact Nat.mul_div_cancel' hFive
  have hBound : 2 ^ m + 1 ≤ 80 * 11 ^ 1002 * 10 ^ 508 := calc
    _ = 5 * (∏ v ∈ B, v) := hRaw.symm
    _ ≤ 5 * (∏ v ∈ B, (v + 1)) :=
      Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun v _ => (show v ≤ v + 1 from Nat.le_succ v))
    _ ≤ 5 * (16 * 11 ^ 1002 * 10 ^ 508) := Nat.mul_le_mul_left _ hSuccessorBound
    _ = _ := by rw [← Nat.mul_assoc, ← Nat.mul_assoc, (by decide : (5 : ℕ) * 16 = 80)]
  have hFloor : (2 : ℕ) ^ 5314 ≤ 2 ^ m + 1 :=
    (Nat.pow_le_pow_right Nat.zero_lt_two hmLo).trans (Nat.le_succ _)
  exact joint_weight_cut.not_ge (hFloor.trans hBound)

#print axioms early_clean_four_binary_impossible

end OMA.Erdos1052Z11NineEarlyCleanFourBinary
