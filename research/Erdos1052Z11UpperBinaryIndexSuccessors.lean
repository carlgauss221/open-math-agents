import Erdos1052Z11BinaryIndexSuccessor
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

namespace OMA.Erdos1052Z11UpperBinaryIndexSuccessors

open OMA.Erdos1052Z11BinaryIndexSuccessor (core45_binary_not_dvd_of_small_successor)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)

set_option maxRecDepth 4096

-- The seed factors were located in FactorDB. The proofs below verify their primality.

private theorem prime_503351 : Nat.Prime 503351 := by
  refine lucas_primality 503351 (7 : ZMod 503351) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 503351 - 1 = [2 ^ 1, 5 ^ 2, 10067 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

private theorem prime_1121268487 : Nat.Prime 1121268487 := by
  refine lucas_primality 1121268487 (3 : ZMod 1121268487) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 1121268487 - 1 = [2 ^ 1, 3 ^ 1, 13 ^ 1, 503 ^ 1, 28579 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

private theorem prime_41582809 : Nat.Prime 41582809 := by
  refine lucas_primality 41582809 (13 : ZMod 41582809) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 41582809 - 1 = [2 ^ 3, 3 ^ 4, 64171 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

private theorem prime_3689573 : Nat.Prime 3689573 := by
  refine lucas_primality 3689573 (2 : ZMod 3689573) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 3689573 - 1 = [2 ^ 2, 19 ^ 1, 43 ^ 1, 1129 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

private theorem prime_478146523363 : Nat.Prime 478146523363 := by
  refine lucas_primality 478146523363 (2 : ZMod 478146523363) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 478146523363 - 1 = [2 ^ 1, 3 ^ 1, 3689573 ^ 1, 21599 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact prime_3689573 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

private theorem prime_434417855820434767471513 : Nat.Prime 434417855820434767471513 := by
  refine lucas_primality 434417855820434767471513 (5 : ZMod 434417855820434767471513) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 434417855820434767471513 - 1 = [2 ^ 3, 3 ^ 1, 7 ^ 1, 43 ^ 1, 47 ^ 1, 2267 ^ 1, 503351 ^ 1, 1121268487 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact prime_503351 | exact prime_1121268487 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

private theorem prime_6023200072877942388867645701 : Nat.Prime 6023200072877942388867645701 := by
  refine lucas_primality 6023200072877942388867645701 (3 : ZMod 6023200072877942388867645701) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 6023200072877942388867645701 - 1 = [2 ^ 2, 5 ^ 2, 1223 ^ 1, 2477 ^ 1, 41582809 ^ 1, 478146523363 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact prime_41582809 | exact prime_478146523363 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

set_option exponentiation.threshold 5000 in
private theorem binary_seed_2267 : 434417855820434767471513 ∣ (2 : ℕ) ^ (2 * 2267) + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

/-- The seed factor at index 2267 forces the unavailable small prime 2393. -/
theorem core45_binary_not_dvd_2267 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    ¬ 2267 ∣ padicValNat 2 n :=
  core45_binary_not_dvd_of_small_successor h hS hm4 he4 hb hCore
    (by decide : Odd 2267) prime_434417855820434767471513
    (by decide) (by decide) binary_seed_2267 (by norm_num : Nat.Prime 2393)
    (by decide) (by decide) (by decide) (by decide) (by
      simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> decide +kernel)

set_option exponentiation.threshold 5000 in
private theorem binary_seed_2477 : 6023200072877942388867645701 ∣ (2 : ℕ) ^ (2 * 2477) + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  reduce_mod_char

/-- The seed factor at index 2477 forces the unavailable small prime 383. -/
theorem core45_binary_not_dvd_2477 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    ¬ 2477 ∣ padicValNat 2 n :=
  core45_binary_not_dvd_of_small_successor h hS hm4 he4 hb hCore
    (by decide : Odd 2477) prime_6023200072877942388867645701
    (by decide) (by decide) binary_seed_2477 (by norm_num : Nat.Prime 383)
    (by decide) (by decide) (by decide) (by decide) (by
      simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> decide +kernel)

end OMA.Erdos1052Z11UpperBinaryIndexSuccessors
