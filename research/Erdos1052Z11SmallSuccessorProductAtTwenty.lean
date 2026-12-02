import Erdos1052Z11SixLargeAtTwentyExponents
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.MaxPowDiv

namespace OMA.Erdos1052Z11SmallSuccessorProductAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents
  (core45_far_six_large_at_twenty_small_product core45_near_six_large_at_twenty_small_product)

set_option exponentiation.threshold 2000
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- With at most twenty exteriors and six large ones, the small successor product
is bounded in both the far and near profiles. -/
theorem core45_small_successor_product_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → (∏ p ∈ S, (p + 1)) ≤ 2 ^ 14 * 10 ^ 503 := by
  intro P T S G hCount hG
  have hSmall : S.card ≤ 14 ∧ (∏ p ∈ S, p) ≤ 10 ^ 503 := by
    by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hNear
      exact core45_near_six_large_at_twenty_small_product h hS hm4 he4 hb hCore hc hcD hCount hG
    · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hNear ⟨c, hc, hcD⟩
      obtain ⟨hSize, hProd⟩ :=
        core45_far_six_large_at_twenty_small_product h hS hm4 he4 hb hCore hAbsent hCount hG
      exact ⟨hSize, hProd.trans (Nat.pow_le_pow_right (by decide) (by decide))⟩
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hPos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hTP (hST hp))).1)).pos
  have hProdLe : (∏ p ∈ S, (p + 1)) ≤ ∏ p ∈ S, 2 * p := by
    apply Finset.prod_le_prod (fun p _ => Nat.zero_le (p + 1))
    intro p hp
    have hpPos := hPos p hp
    omega
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hProdLe
  exact hProdLe.trans (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two hSmall.1) hSmall.2)

/-- The binary and eleven-adic powers contributed by small successors
jointly fit within the successor product bound. -/
theorem core45_small_joint_weight_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 →
      (2 : ℕ) ^ (∑ p ∈ S, padicValNat 2 (p + 1)) * 11 ^ (∑ p ∈ S, padicValNat 11 (p + 1)) ≤
        2 ^ 14 * 10 ^ 503 := by
  intro P T S G hCount hG
  have hDiv (q : ℕ) : q ^ (∑ p ∈ S, padicValNat q (p + 1)) ∣ ∏ p ∈ S, (p + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd (fun p : ℕ => q ^ padicValNat q (p + 1))
      (fun p : ℕ => p + 1) (fun _ _ => pow_padicValNat_dvd)
  have hCoprime := (by decide : Nat.Coprime 2 11).pow
    (∑ p ∈ S, padicValNat 2 (p + 1)) (∑ p ∈ S, padicValNat 11 (p + 1))
  have hJoint := hCoprime.mul_dvd_of_dvd_of_dvd (hDiv 2) (hDiv 11)
  have hPos : 0 < ∏ p ∈ S, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  exact (Nat.le_of_dvd hPos hJoint).trans
    (core45_small_successor_product_at_twenty h hS hm4 he4 hb hCore hCount hG)

#print axioms core45_small_successor_product_at_twenty
#print axioms core45_small_joint_weight_at_twenty

end OMA.Erdos1052Z11SmallSuccessorProductAtTwenty
