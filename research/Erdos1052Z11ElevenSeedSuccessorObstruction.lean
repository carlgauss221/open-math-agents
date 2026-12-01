import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSeedSuccessorObstruction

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

/-- A divisor of the eleven seed's successor contradicts its primality
if its prime factors fall below the exterior floor and outside the core. -/
theorem core45_eleven_seed_not_prime_of_forbidden_successor {n b d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hd : 1 < d) (hdHi : d < 25364273089539473407)
    (hdCore : d.Coprime (22 * ∏ p ∈ coreWith2179742219647188991 b, p))
    (hDvd : d ∣ ((1 + 11 ^ n.factorization 11) / 122) + 1) :
    ¬ ((1 + (11 : ℕ) ^ n.factorization 11) / 122).Prime := by
  intro hPrime
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  let r := d.minFac
  have hrPrime : r.Prime := Nat.minFac_prime (by omega)
  have hrDvd : r ∣ d := Nat.minFac_dvd d
  have hrHi : r < 25364273089539473407 := (Nat.le_of_dvd (by omega) hrDvd).trans_lt hdHi
  have hrAvoid : ¬ r ∣ 22 * ∏ p ∈ C, p := fun hr =>
    hrPrime.not_dvd_one (hdCore.gcd_eq_one ▸ Nat.dvd_gcd hrDvd hr)
  have hrTwo : r ≠ 2 := fun hr => hrAvoid (hr.symm ▸
    ((by decide : 2 ∣ (22 : ℕ)).trans (dvd_mul_right _ _)))
  have hrEleven : r ≠ 11 := fun hr => hrAvoid (hr.symm ▸
    ((by decide : 11 ∣ (22 : ℕ)).trans (dvd_mul_right _ _)))
  have hrOutside : r ∉ C := fun hr => hrAvoid ((Finset.dvd_prod_of_mem id hr).trans
    (dvd_mul_left _ _))
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hYT : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hYP := (Finset.mem_sdiff.mp (mem_of_prime_dvd_prime_product hT hPrime hYT)).1
  have hClosure := (facts hP (supported_eleven (e := n.factorization 11)) E).1
  have hrP := hClosure r hrPrime hrTwo (by simpa using hrEleven) Y hYP (hrDvd.trans hDvd)
  exact hrHi.not_ge (floor_and_cases_of_balance hP E hm4 he4 hb hCoreP r hrP hrOutside).1

#print axioms core45_eleven_seed_not_prime_of_forbidden_successor

end OMA.Erdos1052Z11ElevenSeedSuccessorObstruction
