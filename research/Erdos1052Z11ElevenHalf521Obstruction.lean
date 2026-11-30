import Erdos1052Z11HighBinaryIndexSuccessors
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenHalf521Obstruction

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
set_option exponentiation.threshold 1200

private def oddFactors : List (ℕ × ℕ) :=
  [(3, 1), (5, 3), (7, 1), (11, 1), (521, 1), (809, 1), (1511, 1), (1657, 1), (98993, 1)]

private theorem predecessor_factors_prime (k : ℕ) :
    ∀ row ∈ (2, k) :: oddFactors, row.1.Prime := by
  intro row hRow
  simp only [oddFactors, List.mem_cons, List.not_mem_nil, or_false] at hRow
  rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

private theorem first_prime : Nat.Prime 193054384921066245192001 := by
  apply prime_of_lucas_factors (a := 17) ((2, 6) :: oddFactors)
  · decide +kernel
  · exact predecessor_factors_prime 6
  · reduce_mod_char
  · intro row hRow
    simp only [oddFactors, List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem second_prime : Nat.Prime 96527192460533122596001 := by
  apply prime_of_lucas_factors (a := 26) ((2, 5) :: oddFactors)
  · decide +kernel
  · exact predecessor_factors_prime 5
  · reduce_mod_char
  · intro row hRow
    simp only [oddFactors, List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem first_seed_divisor :
    (193054384921066245192001 : ℕ) ∣ (1 + 11 ^ (1042 : ℕ)) / 122 := by
  decide +kernel

private theorem first_successor :
    193054384921066245192001 + 1 = 2 * (96527192460533122596001 : ℕ) := by
  decide

/-- At this half-index two successor steps force the prime 487 below the exterior floor. -/
theorem core45_eleven_half_ne_521 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    n.factorization 11 / 2 ≠ 521 := by
  intro ht
  have he : n.factorization 11 = 1042 := by omega
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hY : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hFirst : 193054384921066245192001 ∣ Y := by
    change 193054384921066245192001 ∣ (1 + 11 ^ n.factorization 11) / 122
    rw [he]
    exact first_seed_divisor
  have hFirstP := (Finset.mem_sdiff.mp (mem_of_prime_dvd_prime_product hT first_prime
    (hFirst.trans hY))).1
  have hClosure := (facts hP (supported_eleven (e := n.factorization 11)) E).1
  have hSecondDvd : (96527192460533122596001 : ℕ) ∣ 193054384921066245192001 + 1 := by
    rw [first_successor]
    exact dvd_mul_left _ _
  have hSecondP := hClosure _ second_prime (by decide) (by decide) _ hFirstP hSecondDvd
  have hThirdP := hClosure 487 (by norm_num) (by decide) (by decide) _ hSecondP (by decide)
  have hOut : ∀ b ∈ partners, 487 ∉ coreWith2179742219647188991 b := by
    decide +kernel
  have hFloor := (floor_and_cases_of_balance hP E hm4 he4 hb hCoreP 487 hThirdP (hOut b hb)).1
  exact (by decide : ¬ (25364273089539473407 : ℕ) ≤ 487) hFloor

end OMA.Erdos1052Z11ElevenHalf521Obstruction
