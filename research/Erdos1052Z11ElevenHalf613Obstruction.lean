import Erdos1052Z11HighBinaryIndexSuccessors
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenHalf613Obstruction

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private prime_of_lucas_factors from Erdos1052Z11HighBinaryIndexSuccessors
open private mem_of_prime_dvd_prime_product from Erdos1052Z11ExteriorSeedQuotients
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1600

-- FactorDB (https://factordb.com/index.php?query=11%5E1226%2B1) supplied the
-- initial divisor candidate. Lean verifies the numerical claims below.

private theorem prime_1086443 : Nat.Prime 1086443 := by
  apply prime_of_lucas_factors (a := 2) [(2, 1), (7, 1), (71, 1), (1093, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem prime_2172887 : Nat.Prime 2172887 := by
  apply prime_of_lucas_factors (a := 5) [(2, 1), (1086443, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl
    · norm_num
    · exact prime_1086443
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem prime_3150869 : Nat.Prime 3150869 := by
  apply prime_of_lucas_factors (a := 2) [(2, 2), (7, 1), (43, 1), (2617, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem prime_6301739 : Nat.Prime 6301739 := by
  apply prime_of_lucas_factors (a := 2) [(2, 1), (3150869, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl
    · norm_num
    · exact prime_3150869
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem prime_75620869 : Nat.Prime 75620869 := by
  apply prime_of_lucas_factors (a := 6) [(2, 2), (3, 1), (6301739, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_6301739
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem prime_10275206109934819652869 : Nat.Prime 10275206109934819652869 := by
  apply prime_of_lucas_factors (a := 2) [(2, 2), (3, 1), (613, 1), (8501, 1), (2172887, 1), (75620869, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2172887
    · exact prime_75620869
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem prime_9804191 : Nat.Prime 9804191 := by
  apply prime_of_lucas_factors (a := 11) [(2, 1), (5, 1), (11, 1), (19, 1), (4691, 1)]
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

private theorem prime_58825147 : Nat.Prime 58825147 := by
  apply prime_of_lucas_factors (a := 14) [(2, 1), (3, 1), (9804191, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_9804191
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem prime_122786905836041 : Nat.Prime 122786905836041 := by
  apply prime_of_lucas_factors (a := 6) [(2, 3), (5, 1), (52183, 1), (58825147, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_58825147
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem prime_513760305496740982643 : Nat.Prime 513760305496740982643 := by
  apply prime_of_lucas_factors (a := 2) [(2, 1), (59, 2), (601, 1), (122786905836041, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_122786905836041
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem prime_1027520610993481965287 : Nat.Prime 1027520610993481965287 := by
  apply prime_of_lucas_factors (a := 5) [(2, 1), (513760305496740982643, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl
    · norm_num
    · exact prime_513760305496740982643
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem prime_862119131 : Nat.Prime 862119131 := by
  apply prime_of_lucas_factors (a := 6) [(2, 1), (5, 1), (17, 1), (167, 1), (30367, 1)]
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

private theorem prime_1157117805172840051 : Nat.Prime 1157117805172840051 := by
  apply prime_of_lucas_factors (a := 2) [(2, 1), (3, 2), (5, 2), (1543, 1), (1933, 1), (862119131, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_862119131
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem first_seed_divisor :
    (10275206109934819652869 : ℕ) ∣ (1 + 11 ^ (1226 : ℕ)) / 122 := by
  decide +kernel

/-- At this half-index two successor steps force a prime below the exterior floor. -/
theorem core45_eleven_half_ne_613 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    n.factorization 11 / 2 ≠ 613 := by
  intro ht
  have he : n.factorization 11 = 1226 := by omega
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hY : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hFirst : 10275206109934819652869 ∣ Y := by
    change 10275206109934819652869 ∣ (1 + 11 ^ n.factorization 11) / 122
    rw [he]
    exact first_seed_divisor
  have hFirstP := (Finset.mem_sdiff.mp (mem_of_prime_dvd_prime_product hT prime_10275206109934819652869
    (hFirst.trans hY))).1
  have hClosure := (facts hP (supported_eleven (e := n.factorization 11)) E).1
  have hSecondDvd : (1027520610993481965287 : ℕ) ∣ 10275206109934819652869 + 1 := by
    decide +kernel
  have hSecondP := hClosure _ prime_1027520610993481965287 (by decide) (by decide) _ hFirstP hSecondDvd
  have hThirdP := hClosure 1157117805172840051 prime_1157117805172840051 (by decide) (by decide) _ hSecondP (by decide)
  have hOut : ∀ b ∈ partners, 1157117805172840051 ∉ coreWith2179742219647188991 b := by
    decide +kernel
  have hFloor := (floor_and_cases_of_balance hP E hm4 he4 hb hCoreP 1157117805172840051 hThirdP (hOut b hb)).1
  exact (by decide : ¬ (25364273089539473407 : ℕ) ≤ 1157117805172840051) hFloor

end OMA.Erdos1052Z11ElevenHalf613Obstruction
