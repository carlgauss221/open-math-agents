import Erdos1052Z11BinaryIndexSuccessor
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

namespace OMA.Erdos1052Z11HighBinaryIndexSuccessors

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryIndexSuccessor (core45_binary_not_dvd_of_small_successor)

/-- Use all prime factors in a checked factorization of the predecessor in Lucas's criterion. -/
private theorem prime_of_lucas_factors {p a : ℕ} (factors : List (ℕ × ℕ))
    (hProduct : (factors.map (fun row => row.1 ^ row.2)).prod = p - 1)
    (hPrime : ∀ row ∈ factors, row.1.Prime)
    (hOne : (a : ZMod p) ^ (p - 1) = 1)
    (hWitness : ∀ row ∈ factors, (a : ZMod p) ^ ((p - 1) / row.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) hOne ?_
  intro q hq hDvd
  rw [← hProduct] at hDvd
  obtain ⟨factor, hFactor, hDvd⟩ := (Prime.dvd_prod_iff hq.prime).mp hDvd
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hFactor
  have hEq := (Nat.prime_dvd_prime_iff_eq hq (hPrime row hRow)).mp (hq.dvd_of_dvd_pow hDvd)
  rw [hEq]
  exact hWitness row hRow

-- The initial candidate divisors come from FactorDB. The primality and modular
-- computations in each certificate are verified by Lean.

set_option maxRecDepth 4096 in
private theorem prime_4395497 : Nat.Prime 4395497 := by
  apply prime_of_lucas_factors (a := 3) [(2, 3), (7, 2), (11213, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_2164868701 : Nat.Prime 2164868701 := by
  apply prime_of_lucas_factors (a := 2) [(2, 2), (3, 1), (5, 2), (1847, 1), (3907, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_177519233483 : Nat.Prime 177519233483 := by
  apply prime_of_lucas_factors (a := 2) [(2, 1), (41, 1), (2164868701, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2164868701
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_36123396542237915182866917 : Nat.Prime 36123396542237915182866917 := by
  apply prime_of_lucas_factors (a := 3) [(2, 2), (7, 1), (1103, 1), (1499, 1), (4395497, 1), (177519233483, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4395497
    · exact prime_177519233483
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_9315343 : Nat.Prime 9315343 := by
  apply prime_of_lucas_factors (a := 3) [(2, 1), (3, 2), (37, 1), (71, 1), (197, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_20597946683690433881641 : Nat.Prime 20597946683690433881641 := by
  apply prime_of_lucas_factors (a := 19) [(2, 3), (3, 1), (5, 1), (1741, 1), (47869, 1), (221101, 1), (9315343, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_9315343
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_28136152951 : Nat.Prime 28136152951 := by
  apply prime_of_lucas_factors (a := 3) [(2, 1), (3, 1), (5, 2), (89, 1), (409, 1), (5153, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_6415042872829 : Nat.Prime 6415042872829 := by
  apply prime_of_lucas_factors (a := 2) [(2, 2), (3, 1), (19, 1), (28136152951, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_28136152951
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_252587078442657646537 : Nat.Prime 252587078442657646537 := by
  apply prime_of_lucas_factors (a := 7) [(2, 3), (3, 1), (829, 1), (1979, 1), (6415042872829, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6415042872829
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem small_successors_absent :
    ∀ b ∈ partners, 13 ∉ coreWith2179742219647188991 b ∧
      29 ∉ coreWith2179742219647188991 b := by
  decide +kernel

private theorem factor_1499_divides_seed :
    36123396542237915182866917 ∣ (2 : ℕ) ^ (2 * 1499) + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  reduce_mod_char

/-- Index 1499 would force the unavailable prime 29 into the simple factors. -/
theorem core45_binary_not_dvd_1499 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    ¬ 1499 ∣ padicValNat 2 n :=
  core45_binary_not_dvd_of_small_successor (q := 36123396542237915182866917) (p := 29)
    h hS hm4 he4 hb hCore (by decide) prime_36123396542237915182866917
    (by decide) (by decide) factor_1499_divides_seed (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (small_successors_absent b hb).2

private theorem factor_1741_divides_seed :
    20597946683690433881641 ∣ (2 : ℕ) ^ (2 * 1741) + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  reduce_mod_char

/-- Index 1741 would force the unavailable prime 13 into the simple factors. -/
theorem core45_binary_not_dvd_1741 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    ¬ 1741 ∣ padicValNat 2 n :=
  core45_binary_not_dvd_of_small_successor (q := 20597946683690433881641) (p := 13)
    h hS hm4 he4 hb hCore (by decide) prime_20597946683690433881641
    (by decide) (by decide) factor_1741_divides_seed (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (small_successors_absent b hb).1

private theorem factor_1979_divides_seed :
    252587078442657646537 ∣ (2 : ℕ) ^ (2 * 1979) + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  reduce_mod_char

/-- Index 1979 would force the unavailable prime 29 into the simple factors. -/
theorem core45_binary_not_dvd_1979 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    ¬ 1979 ∣ padicValNat 2 n :=
  core45_binary_not_dvd_of_small_successor (q := 252587078442657646537) (p := 29)
    h hS hm4 he4 hb hCore (by decide) prime_252587078442657646537
    (by decide) (by decide) factor_1979_divides_seed (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (small_successors_absent b hb).2

end OMA.Erdos1052Z11HighBinaryIndexSuccessors
