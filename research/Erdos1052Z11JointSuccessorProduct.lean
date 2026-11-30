import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace OMA.Erdos1052Z11JointSuccessorProduct

open scoped BigOperators

private theorem two_eleven_powers_dvd_successor (p : ℕ) :
    (2 : ℕ) ^ padicValNat 2 (p + 1) * 11 ^ padicValNat 11 (p + 1) ∣ p + 1 :=
  ((by decide : Nat.Coprime 2 11).pow _ _).mul_dvd_of_dvd_of_dvd
    pow_padicValNat_dvd pow_padicValNat_dvd

/-- The two valuations together consume at most the product of the successors. -/
theorem joint_successor_product_le_of_bound {U : Finset ℕ} {r a b M : ℕ}
    (hPositive : ∀ p ∈ U, 0 < p) (hUProd : (∏ p ∈ U, p) ≤ M)
    (ha : a ≤ padicValNat 2 (r + 1) + ∑ p ∈ U, padicValNat 2 (p + 1))
    (hb : b ≤ padicValNat 11 (r + 1) + ∑ p ∈ U, padicValNat 11 (p + 1)) :
    2 ^ a * 11 ^ b ≤ (r + 1) * (2 ^ U.card * M) := by
  let v₂ (p : ℕ) := padicValNat 2 (p + 1)
  let v₁₁ (p : ℕ) := padicValNat 11 (p + 1)
  have hDivU : (2 : ℕ) ^ (∑ p ∈ U, v₂ p) * 11 ^ (∑ p ∈ U, v₁₁ p) ∣
      ∏ p ∈ U, (p + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum U v₂ (2 : ℕ),
      ← Finset.prod_pow_eq_pow_sum U v₁₁ (11 : ℕ), ← Finset.prod_mul_distrib]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => two_eleven_powers_dvd_successor p)
  have hSizeU : (∏ p ∈ U, (p + 1)) ≤ (2 : ℕ) ^ U.card * M := calc
    _ ≤ ∏ p ∈ U, 2 * p :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => by
        have hpPos := hPositive p hp
        omega
    _ = 2 ^ U.card * ∏ p ∈ U, p := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ _ := Nat.mul_le_mul_left _ hUProd
  have hSuccessorsPos : 0 < ∏ p ∈ U, (p + 1) :=
    Finset.prod_pos fun p _ => Nat.succ_pos p
  calc
    _ ≤ (2 : ℕ) ^ (v₂ r + ∑ p ∈ U, v₂ p) * 11 ^ (v₁₁ r + ∑ p ∈ U, v₁₁ p) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)
    _ = (2 ^ v₂ r * 11 ^ v₁₁ r) * (2 ^ (∑ p ∈ U, v₂ p) * 11 ^ (∑ p ∈ U, v₁₁ p)) := by
      rw [pow_add, pow_add]
      ac_rfl
    _ ≤ (r + 1) * ∏ p ∈ U, (p + 1) :=
      Nat.mul_le_mul (Nat.le_of_dvd (Nat.succ_pos r) (two_eleven_powers_dvd_successor r))
        (Nat.le_of_dvd hSuccessorsPos hDivU)
    _ ≤ _ := Nat.mul_le_mul_left _ hSizeU

/-- The far twelve-prime budget is the specialization with product at most 10^806. -/
theorem joint_successor_product_le {U : Finset ℕ} {r a b : ℕ}
    (hPositive : ∀ p ∈ U, 0 < p) (hUCard : U.card = 12)
    (hUProd : (∏ p ∈ U, p) ≤ 10 ^ 806)
    (ha : a ≤ padicValNat 2 (r + 1) + ∑ p ∈ U, padicValNat 2 (p + 1))
    (hb : b ≤ padicValNat 11 (r + 1) + ∑ p ∈ U, padicValNat 11 (p + 1)) :
    2 ^ a * 11 ^ b ≤ (r + 1) * (2 ^ 12 * 10 ^ 806) := by
  simpa only [hUCard] using joint_successor_product_le_of_bound hPositive hUProd ha hb

#print axioms joint_successor_product_le_of_bound
#print axioms joint_successor_product_le

end OMA.Erdos1052Z11JointSuccessorProduct
