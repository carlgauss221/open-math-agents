import Erdos1052Z11HighBinaryIndexSuccessors
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenHalf641Obstruction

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

set_option maxRecDepth 14000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1700

private theorem prime_323371793 : Nat.Prime 323371793 := by
  apply prime_of_lucas_factors (a := 3) [(2, 4), (19, 1), (257, 1), (4139, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl <;> norm_num
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private def predecessorFactors : List (ℕ × ℕ) :=
  [(2, 2), (3, 1), (233, 1), (641, 1), (1987, 1), (586921, 1), (638893, 1), (323371793, 1)]

private theorem seed_prime : Nat.Prime 431820222694237028777054473429 := by
  apply prime_of_lucas_factors (a := 6) predecessorFactors
  · decide +kernel
  · intro row hRow
    simp only [predecessorFactors, List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_323371793 | norm_num
  · reduce_mod_char
  · intro row hRow
    simp only [predecessorFactors, List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem seed_divisibility :
    (431820222694237028777054473429 : ℕ) ∣ (1 + 11 ^ (1282 : ℕ)) / 122 := by
  decide +kernel

/-- At eleven half-index 641 the seed forces 79 below the exterior prime floor. -/
theorem core45_eleven_half_ne_641 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    n.factorization 11 / 2 ≠ 641 := by
  intro ht
  have he : n.factorization 11 = 1282 := by omega
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hY : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hSeed : 431820222694237028777054473429 ∣ Y := by
    dsimp only [Y]
    rw [he]
    exact seed_divisibility
  have hSeedP := (Finset.mem_sdiff.mp (mem_of_prime_dvd_prime_product hT seed_prime
    (hSeed.trans hY))).1
  have hClosure := (facts hP (supported_eleven (e := n.factorization 11)) E).1
  have h79Dvd : (79 : ℕ) ∣ 431820222694237028777054473429 + 1 := by decide +kernel
  have h79P := hClosure 79 (by norm_num) (by decide) (by decide) _ hSeedP h79Dvd
  have hOutside : ∀ b ∈ partners, 79 ∉ coreWith2179742219647188991 b := by
    decide +kernel
  have hFloor := (floor_and_cases_of_balance hP E hm4 he4 hb hCoreP 79 h79P (hOutside b hb)).1
  exact (by decide : ¬ (25364273089539473407 : ℕ) ≤ 79) hFloor

#print axioms core45_eleven_half_ne_641

end OMA.Erdos1052Z11ElevenHalf641Obstruction
