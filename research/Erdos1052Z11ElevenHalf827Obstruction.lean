import Erdos1052Z11HighBinaryIndexSuccessors
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenHalf827Obstruction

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
set_option exponentiation.threshold 1900

private theorem prime_249262609 : Nat.Prime 249262609 := by
  apply prime_of_lucas_factors (a := 11) [(2, 4), (3, 1), (7, 2), (131, 1), (809, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem prime_82256660971 : Nat.Prime 82256660971 := by
  apply prime_of_lucas_factors (a := 3) [(2, 1), (3, 1), (5, 1), (11, 1), (249262609, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_249262609 | norm_num
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem prime_2547488790271871 : Nat.Prime 2547488790271871 := by
  apply prime_of_lucas_factors (a := 23) [(2, 1), (5, 1), (19, 1), (163, 1), (82256660971, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_82256660971 | norm_num
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem seed_prime : Nat.Prime 7845623506862214168509 := by
  apply prime_of_lucas_factors (a := 2) [(2, 2), (7, 2), (19, 1), (827, 1), (2547488790271871, 1)]
  · decide +kernel
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_2547488790271871 | norm_num
  · reduce_mod_char
  · intro row hRow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide +kernel

private theorem seed_divisibility :
    (7845623506862214168509 : ℕ) ∣ (1 + 11 ^ (1654 : ℕ)) / 122 := by
  decide +kernel

/-- At eleven half-index 827 the seed forces 63311 below the exterior prime floor. -/
theorem core45_eleven_half_ne_827 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    n.factorization 11 / 2 ≠ 827 := by
  intro ht
  have he : n.factorization 11 = 1654 := by omega
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hY : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hSeed : 7845623506862214168509 ∣ Y := by
    dsimp only [Y]
    rw [he]
    exact seed_divisibility
  have hSeedP := (Finset.mem_sdiff.mp (mem_of_prime_dvd_prime_product hT seed_prime
    (hSeed.trans hY))).1
  have hClosure := (facts hP (supported_eleven (e := n.factorization 11)) E).1
  have h63311Dvd : (63311 : ℕ) ∣ 7845623506862214168509 + 1 := by decide +kernel
  have h63311P := hClosure 63311 (by norm_num) (by decide) (by decide) _ hSeedP h63311Dvd
  have hOutside : ∀ b ∈ partners, 63311 ∉ coreWith2179742219647188991 b := by
    decide +kernel
  have hFloor := (floor_and_cases_of_balance hP E hm4 he4 hb hCoreP 63311 h63311P (hOutside b hb)).1
  exact (by decide : ¬ (25364273089539473407 : ℕ) ≤ 63311) hFloor

#print axioms core45_eleven_half_ne_827

end OMA.Erdos1052Z11ElevenHalf827Obstruction
