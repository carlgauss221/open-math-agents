import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PrimeElevenSeedAt2998Obstruction

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private mem_of_prime_dvd_prime_product from Erdos1052Z11ExteriorSeedQuotients
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 12000

private theorem eleven_seed_successor_dvd_137 :
    (137 : ℕ) ∣ ((1 + 11 ^ (2998 : ℕ)) / 122) + 1 := by
  decide +kernel

private theorem prime_137 : Nat.Prime 137 := by
  norm_num

private theorem prime_137_outside_core :
    ∀ b ∈ partners, 137 ∉ coreWith2179742219647188991 b := by
  decide +kernel

/-- A prime eleven seed at exponent 2998 would force 137 below the exterior floor. -/
theorem core45_eleven_seed_not_prime_at_2998 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2998) :
    ¬ Nat.Prime ((1 + 11 ^ (2998 : ℕ)) / 122) := by
  intro hPrime
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hY : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hYPrime : Y.Prime := by simpa only [Y, he] using hPrime
  have hYP := (Finset.mem_sdiff.mp (mem_of_prime_dvd_prime_product hT hYPrime hY)).1
  have h137 : (137 : ℕ) ∣ Y + 1 := by
    simpa only [Y, he] using eleven_seed_successor_dvd_137
  have hClosure := (facts hP (supported_eleven (e := n.factorization 11)) E).1
  have h137P := hClosure 137 prime_137 (by decide) (by decide) Y hYP h137
  have hFloor := (floor_and_cases_of_balance hP E hm4 he4 hb hCoreP 137 h137P
    (prime_137_outside_core b hb)).1
  exact (by decide : ¬ (25364273089539473407 : ℕ) ≤ 137) hFloor

#print axioms core45_eleven_seed_not_prime_at_2998

end OMA.Erdos1052Z11PrimeElevenSeedAt2998Obstruction
