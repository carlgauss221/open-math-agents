import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11JointSuccessorProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourLargeJointValuationBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11JointSuccessorProduct (joint_successor_product_le_of_bound)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

theorem large_exterior_filter_eq_sdiff (T : Finset ℕ) :
    T.filter (fun p => 10 ^ 45 < p) = T \ T.filter (fun p => p ≤ 10 ^ 45) := by
  simpa only [not_le] using Finset.filter_not (fun p : ℕ => p ≤ 10 ^ 45) T

/-- After budgeting the core and the other large successors, the remaining
two prime powers are bounded by the successor of r and the small product. -/
theorem core45_four_large_joint_valuation_bound_of_product {n b r M j : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    S.card ≤ 14 → (∏ p ∈ S, p) ≤ M →
    (∑ p ∈ G, padicValNat 2 (p + 1)) = padicValNat 2 (r + 1) + 3 →
    (∑ p ∈ G, padicValNat 11 (p + 1)) ≤ padicValNat 11 (r + 1) + j →
    2 ^ (padicValNat 2 n - 382) * 11 ^ (n.factorization 11 - (80 + j)) ≤
      (r + 1) * (2 ^ 14 * M) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let w₂ (p : ℕ) := padicValNat 2 (p + 1)
  let w₁₁ (p : ℕ) := padicValNat 11 (p + 1)
  change S.card ≤ 14 → (∏ p ∈ S, p) ≤ M →
    (∑ p ∈ G, w₂ p) = w₂ r + 3 → (∑ p ∈ G, w₁₁ p) ≤ w₁₁ r + j → _
  intro hSCard hSProd hG2 hG11
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hSplit (w : ℕ → ℕ) : (∑ p ∈ S, w p) + (∑ p ∈ G, w p) = ∑ p ∈ T, w p := by
    simpa only [S, G, not_le] using
      Finset.sum_filter_add_sum_filter_not T (fun p => p ≤ (10 : ℕ) ^ 45) w
  have hBinary : m = (∑ p ∈ T, w₂ p) + 379 := exterior_binary_weight hP E hm4 he4 hb hCP
  rw [← hSplit w₂, hG2] at hBinary
  have hBinaryBudget : m - 382 ≤ w₂ r + ∑ p ∈ S, w₂ p := by omega
  have hEleven : e = ∑ p ∈ P, w₁₁ p := core45_eleven_weight_eq hP E hm4 he4
  rw [← Finset.sum_sdiff (f := w₁₁) hCP] at hEleven
  change e = (∑ p ∈ T, w₁₁ p) + ∑ p ∈ C, w₁₁ p at hEleven
  rw [← hSplit w₁₁] at hEleven
  have hCore11 : (∑ p ∈ C, w₁₁ p) ≤ 80 := core45_eleven_successor_weight_le hb
  have hElevenBudget : e - (80 + j) ≤ w₁₁ r + ∑ p ∈ S, w₁₁ p := by omega
  have hPositive (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (hP p (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).1.pos
  calc
    _ ≤ (r + 1) * (2 ^ S.card * M) :=
      joint_successor_product_le_of_bound hPositive hSProd hBinaryBudget hElevenBudget
    _ ≤ _ := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two hSCard))

set_option exponentiation.threshold 635 in
/-- In the four-large-exterior case, the joint valuation bound uses only
the successor of r and the fixed small-product bound. -/
theorem core45_four_large_joint_valuation_bound {n b r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (_he838 : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    r ∈ G → S.card ≤ 14 → (∏ p ∈ S, p) ≤ 10 ^ 630 →
    (∑ p ∈ G, padicValNat 2 (p + 1)) = padicValNat 2 (r + 1) + 3 →
    (∑ p ∈ G, padicValNat 11 (p + 1)) ≤ padicValNat 11 (r + 1) + 638 →
    2 ^ (padicValNat 2 n - 382) * 11 ^ (n.factorization 11 - 720) ≤
      (r + 1) * 10 ^ 635 := by
  dsimp only
  intro _hr hSCard hSProd hG2 hG11
  let m := padicValNat 2 n
  let e := n.factorization 11
  have hBound := core45_four_large_joint_valuation_bound_of_product
    h hS hm4 he4 hb hCore hSCard hSProd hG2 hG11
  calc
    _ ≤ 2 ^ (m - 382) * 11 ^ (e - (80 + 638)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (by decide) _))
    _ ≤ _ := hBound
    _ ≤ _ := Nat.mul_le_mul_left _ (by decide +kernel)

#print axioms large_exterior_filter_eq_sdiff
#print axioms core45_four_large_joint_valuation_bound_of_product
#print axioms core45_four_large_joint_valuation_bound

end OMA.Erdos1052Z11FourLargeJointValuationBound
