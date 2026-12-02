import Erdos1052Z11Core45FarSieveData
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private free_data free_lower from Erdos1052Z11Core45FarSieveData
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

/-- A prime divisor of the normalized seeds has no successor prime below the
first free core factor, apart from 2 and 11. -/
theorem core45_seed_divisor_successor_no_small_prime {n b q r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hqPrime : q.Prime)
    (hqSeed : q ∣ ((2 ^ padicValNat 2 n + 1) / 5) * ((1 + 11 ^ n.factorization 11) / 122))
    (hrPrime : r.Prime) (hrTwo : r ≠ 2) (hrEleven : r ≠ 11) (hrSmall : r < 907039141) :
    ¬ r ∣ q + 1 := by
  intro hrDvd
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hqDvd : q ∣ ∏ p ∈ T, p :=
    hqSeed.trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  obtain ⟨p, hpT, hqp⟩ := (Prime.dvd_finsetProd_iff hqPrime.prime _).mp hqDvd
  have hpPrime := (hP p (Finset.mem_sdiff.mp hpT).1).1
  have hqT : q ∈ T := ((Nat.prime_dvd_prime_iff_eq hqPrime hpPrime).mp hqp).symm ▸ hpT
  obtain ⟨hqP, hqNotC⟩ := Finset.mem_sdiff.mp hqT
  obtain ⟨hSuccessor, _, hUnique, hFive, _, _, _, hSixtyOne⟩ :=
    facts hP (supported_eleven (e := n.factorization 11)) hBalance
  have hrNo11 : r ∉ ({11} : Finset ℕ) := by
    simpa only [Finset.mem_singleton] using hrEleven
  have hrP : r ∈ P := hSuccessor r hrPrime hrTwo hrNo11 q hqP hrDvd
  have hrC : r ∈ C := by
    by_contra hrNotC
    have hFloor := (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP r hrP hrNotC).1
    exact hrSmall.not_ge ((by decide : 907039141 ≤ 25364273089539473407).trans hFloor)
  obtain ⟨_, _, hCover⟩ := free_data b hb
  rcases hCover r hrC with rfl | rfl | hrFree | ⟨z, hz, hzDvd⟩
  · exact hFive 5 (by decide) (by decide) (by decide) (five_dvd_binary_seed hm4) q hqP hrDvd
  · exact hSixtyOne 61 (by decide) (by decide) (by decide)
      (sixty_one_dvd_eleven_pow_add_one he4) q hqP hrDvd
  · exact hrSmall.not_ge (free_lower b hb r hrFree)
  · have hqEq := hUnique r hrPrime hrTwo hrNo11 q hqP z (hCP hz) hrDvd hzDvd
    exact hqNotC (hqEq.symm ▸ hz)

#print axioms core45_seed_divisor_successor_no_small_prime

end OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor
