import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45NoSmallSeedDivisor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

/-- Every nontrivial divisor of a normalized seed is at least the
lower bound on exterior primes of the two cores. -/
theorem core45_no_small_normalized_seed_divisor {n b d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hd : 1 < d) (hdHi : d < 25364273089539473407) :
    (¬ d ∣ (2 ^ padicValNat 2 n + 1) / 5) ∧ (¬ d ∣ (1 + 11 ^ n.factorization 11) / 122) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hSeeds : X * Y ∣ ∏ p ∈ T, p := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hExclude : ¬ d ∣ ∏ p ∈ T, p := by
    intro hDvd
    obtain ⟨p, hpPrime, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    obtain ⟨q, hq, hpq⟩ := (hpPrime.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp (hpd.trans hDvd)
    obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
    have hqPrime := (hP q hqP).1
    have hpEq : p = q := by
      rcases hqPrime.eq_one_or_self_of_dvd p hpq with hpOne | hpEq
      · exact (hpPrime.ne_one hpOne).elim
      · exact hpEq
    have hqFloor := (floor_and_cases_of_balance hP E hm4 he4 hb hCP q hqP hqOut).1
    have hpLe := Nat.le_of_dvd (by omega : 0 < d) hpd
    omega
  exact ⟨fun hDX => hExclude ((hDX.trans (dvd_mul_right X Y)).trans hSeeds),
    fun hDY => hExclude ((hDY.trans (dvd_mul_left Y X)).trans hSeeds)⟩

end OMA.Erdos1052Z11Core45NoSmallSeedDivisor
