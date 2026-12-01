import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11BinarySeedSuccessorWeightSum

open scoped BigOperators

/-- A power of eleven contributed by distinct binary seed divisors is bounded
by their combined successor product. -/
theorem binary_seed_successor_weight_pow_le {m : ℕ} {B : Finset ℕ}
    (hPrime : ∀ p ∈ B, p.Prime) (hSeed : ∀ p ∈ B, p ∣ 2 ^ m + 1) :
    11 ^ (∑ p ∈ B, padicValNat 11 (p + 1)) ≤ 2 ^ (m + B.card + 1) := by
  have hPow : 11 ^ (∑ p ∈ B, padicValNat 11 (p + 1)) ∣ ∏ p ∈ B, (p + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd
  have hProd : (∏ p ∈ B, p) ∣ 2 ^ m + 1 :=
    Finset.prod_primes_dvd _ (fun p hp => (hPrime p hp).prime) hSeed
  have hBinary : (2 : ℕ) ^ m + 1 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]
    have hPos : 0 < (2 : ℕ) ^ m := Nat.pow_pos (by decide)
    omega
  calc
    _ ≤ ∏ p ∈ B, (p + 1) := Nat.le_of_dvd (Finset.prod_pos fun p _ => Nat.succ_pos p) hPow
    _ ≤ ∏ p ∈ B, 2 * p := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      have hPos := (hPrime p hp).pos
      omega
    _ = 2 ^ B.card * ∏ p ∈ B, p := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ 2 ^ B.card * 2 ^ (m + 1) :=
      Nat.mul_le_mul_left _ ((Nat.le_of_dvd (Nat.succ_pos _) hProd).trans hBinary)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- Four distinct prime divisors of the binary seed contribute at most
`(m + 5) / 3` to the sum of eleven-adic successor valuations. -/
theorem binary_seed_successor_weight_sum_le {m : ℕ} {B : Finset ℕ}
    (hPrime : ∀ p ∈ B, p.Prime) (hSeed : ∀ p ∈ B, p ∣ 2 ^ m + 1) (hCard : B.card ≤ 4) :
    (∑ p ∈ B, padicValNat 11 (p + 1)) ≤ (m + 5) / 3 := by
  let w := ∑ p ∈ B, padicValNat 11 (p + 1)
  have hBound : (11 : ℕ) ^ w ≤ 2 ^ (m + 5) :=
    (binary_seed_successor_weight_pow_le hPrime hSeed).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hPow : (2 : ℕ) ^ (3 * w) ≤ 2 ^ (m + 5) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by decide : (2 : ℕ) ^ 3 ≤ 11) w).trans hBound
  have hExponent := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hPow
  change w ≤ (m + 5) / 3
  omega

/-- Comparing `11^24` with `2^83` improves the bound for the same four divisors. -/
theorem binary_seed_successor_weight_sum_le_refined {m : ℕ} {B : Finset ℕ}
    (hPrime : ∀ p ∈ B, p.Prime) (hSeed : ∀ p ∈ B, p ∣ 2 ^ m + 1) (hCard : B.card ≤ 4) :
    (∑ p ∈ B, padicValNat 11 (p + 1)) ≤ 24 * (m + 5) / 83 := by
  let w := ∑ p ∈ B, padicValNat 11 (p + 1)
  have hBound : (11 : ℕ) ^ w ≤ 2 ^ (m + 5) :=
    (binary_seed_successor_weight_pow_le hPrime hSeed).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hPow : (2 : ℕ) ^ (83 * w) ≤ 2 ^ ((m + 5) * 24) := calc
    _ = ((2 : ℕ) ^ 83) ^ w := pow_mul _ _ _
    _ ≤ ((11 : ℕ) ^ 24) ^ w := Nat.pow_le_pow_left (by decide +kernel) w
    _ = ((11 : ℕ) ^ w) ^ 24 := by simp only [← pow_mul, Nat.mul_comm 24 w]
    _ ≤ ((2 : ℕ) ^ (m + 5)) ^ 24 := Nat.pow_le_pow_left hBound 24
    _ = _ := (pow_mul _ _ _).symm
  have hExponent := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hPow
  change w ≤ 24 * (m + 5) / 83
  omega

#print axioms binary_seed_successor_weight_pow_le
#print axioms binary_seed_successor_weight_sum_le
#print axioms binary_seed_successor_weight_sum_le_refined

end OMA.Erdos1052Z11BinarySeedSuccessorWeightSum
