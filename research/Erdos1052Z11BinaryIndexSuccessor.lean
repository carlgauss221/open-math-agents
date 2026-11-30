import Erdos1052Z11WeightedExteriorAfterCore45
import Mathlib.Algebra.Ring.GeomSum
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryIndexSuccessor

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

/-- Odd divisibility of the index supplies a binary factor at the doubled index. -/
theorem binary_seed_dvd_of_odd_index {m j : ℕ}
    (hm4 : m % 4 = 2) (hj : Odd j) (hjDvd : j ∣ m) :
    (2 : ℕ) ^ (2 * j) + 1 ∣ 2 ^ m + 1 := by
  obtain ⟨k,hk⟩ := hj.coprime_two_left.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ m) hjDvd
  have hkOdd : Odd k := by
    apply Nat.odd_iff.mpr
    by_contra hkOne
    obtain ⟨r,rfl⟩ : 2 ∣ k := by omega
    have hFour : 4 ∣ m := ⟨j * r, by rw [hk]; ring⟩
    omega
  have hPower : (2 : ℕ) ^ m = (2 ^ (2 * j)) ^ k := by
    rw [hk, pow_mul]
  rw [hPower]
  simpa only [one_pow] using hkOdd.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ (2 * j)) 1

/-- A seed factor with an unavailable small prime in its successor excludes its odd index. -/
theorem core45_binary_not_dvd_of_small_successor {n b j q p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hj : Odd j) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
    (hqSeed : q ∣ (2 : ℕ) ^ (2 * j) + 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hpSucc : p ∣ q + 1)
    (hpSmall : p < 25364273089539473407) (hpOut : p ∉ coreWith2179742219647188991 b) :
    ¬ j ∣ padicValNat 2 n := by
  intro hjDvd
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hK (r : ℕ) (hr : r.Prime) (hrDvd : r ∣ 11 ^ n.factorization 11) :
      r ∈ ({11} : Finset ℕ) :=
    Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow hrDvd))
  obtain ⟨successor,seed,_⟩ := facts hP hK E
  have hqP := seed q hq hq2 (by simpa only [Finset.mem_singleton] using hq11)
    (hqSeed.trans (binary_seed_dvd_of_odd_index hm4 hj hjDvd))
  have hpP := successor p hp hp2 (by simpa only [Finset.mem_singleton] using hp11) q hqP hpSucc
  exact (not_lt_of_ge (floor_and_cases_of_balance hP E hm4 he4 hb hCoreP p hpP hpOut).1) hpSmall

end OMA.Erdos1052Z11BinaryIndexSuccessor
