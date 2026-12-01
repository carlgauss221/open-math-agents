import Erdos1052Z11HighBinaryIndexSuccessors
import Erdos1052Z11BinaryIndexSuccessor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryHalf3613Obstruction

open OMA.Erdos1052Z11BinaryIndexSuccessor (core45_binary_not_dvd_of_small_successor)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open private prime_of_lucas_factors from Erdos1052Z11HighBinaryIndexSuccessors

set_option maxRecDepth 14000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 10000

private theorem prime_488737237 : Nat.Prime 488737237 := by
  apply prime_of_lucas_factors (a := 2) [(2, 2), (3, 1), (13, 1), (541, 1), (5791, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private def predecessorFactors : List (ℕ × ℕ) :=
  [(2, 3), (3, 1), (7, 1), (11, 1), (283, 1), (383, 1), (3613, 1), (488737237, 1)]

private theorem seed_prime : Nat.Prime 353696341146918571033 := by
  apply prime_of_lucas_factors (a := 5) predecessorFactors
  · decide +kernel
  · intro row hRow
    simp only [predecessorFactors, List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_488737237 | norm_num
  · reduce_mod_char
  · intro row hRow
    simp only [predecessorFactors, List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem seed_dvd : (353696341146918571033 : ℕ) ∣ 2 ^ (2 * 3613) + 1 := by
  decide +kernel

/-- At binary half-index 3613 the seed forces a successor prime below
both exterior floors. -/
theorem core45_binary_half_ne_3613 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    padicValNat 2 n / 2 ≠ 3613 := by
  intro hs
  have hm : padicValNat 2 n = 2 * 3613 := by omega
  have hOut : ∀ b ∈ partners, 103 ∉ coreWith2179742219647188991 b := by decide +kernel
  have hIndex := core45_binary_not_dvd_of_small_successor h hS hm4 he4 hb hCore
    (j := 3613) (q := 353696341146918571033) (p := 103)
    (by decide) seed_prime (by decide) (by decide) seed_dvd (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide) (hOut b hb)
  apply hIndex
  rw [hm]
  decide

#print axioms core45_binary_half_ne_3613

end OMA.Erdos1052Z11BinaryHalf3613Obstruction
