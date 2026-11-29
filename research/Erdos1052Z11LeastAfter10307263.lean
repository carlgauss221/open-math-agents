import Erdos1052Z11SieveAfter10307263
import Erdos1052Z11Upper253755392After10307263
import Erdos1052Z11SourcesAt46137211
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LeastAfter10307263

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11SieveAfter10307263 (exists_least_cases_of_balance)
open OMA.Erdos1052Z11Upper253755392After10307263 (further_prime_lt_253755392_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private prime30271 prime228223 prime493567 prime524287 prime1048573 prime1331923
  prime2704591 prime7496191 prime10307263 from Erdos1052Z11SourcesAt46137211

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def candidates : Finset ℕ :=
  {77948683, 87093247, 119002003, 252706303, 253755391}

/-- The upper bound and finite sieve determine a list containing the next least simple prime. -/
theorem least_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : coreWith103 ⊆ P) (hNo461 : 46137211 ∉ P) :
    ∃ p ∈ candidates, p ∈ P ∧ p ∉ coreWith103 ∧
      ∀ q ∈ P, q ∉ coreWith103 → p ≤ q := by
  have hcases := exists_least_cases_of_balance hP E hm4 he4 hC hNo461
    (by decide) (further_prime_lt_253755392_of_balance hP E hm4 he4 hC)
  have hFiltered : OMA.Erdos1052Z11SieveAfter10307263.candidates.filter
      (fun q => q < 253755392) = candidates := by decide
  rwa [hFiltered] at hcases

private theorem core_primes : ∀ p ∈ coreWith103, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 := by
  intro p hp
  have hSet : coreWith103 =
      {3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933, 30271, 228223, 493567,
        524287, 1048573, 1331923, 2704591, 7496191, 10307263} := by decide
  rw [hSet] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact ⟨prime30271, by decide, by decide⟩
  · exact ⟨prime228223, by decide, by decide⟩
  · exact ⟨prime493567, by decide, by decide⟩
  · exact ⟨prime524287, by decide, by decide⟩
  · exact ⟨prime1048573, by decide, by decide⟩
  · exact ⟨prime1331923, by decide, by decide⟩
  · exact ⟨prime2704591, by decide, by decide⟩
  · exact ⟨prime7496191, by decide, by decide⟩
  · exact ⟨prime10307263, by decide, by decide⟩

/-- The same list describes the least additional simple divisor of the integer itself. -/
theorem least_divisor_cases {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ p ∈ coreWith103, p ∣ n) (hNo461 : ¬ 46137211 ∣ n) :
    ∃ p ∈ candidates, p.Prime ∧ p ∣ n ∧ p ∉ coreWith103 ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith103 → p ≤ q := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  have hpd {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hC : coreWith103 ⊆ P := by
    intro q hq
    obtain ⟨hqPrime, hq2, hq11⟩ := core_primes q hq
    exact hmem hqPrime hq2 hq11 (hD q hq)
  obtain ⟨p, hpc, hp, hpo, hmin⟩ := least_cases_of_balance hP E hm4 he4 hC
    (fun hp => hNo461 (hpd hp))
  refine ⟨p, hpc, (hP p hp).1, hpd hp, hpo, ?_⟩
  intro q hq hq2 hq11 hqd hqo
  exact hmin q (hmem hq hq2 hq11 hqd) hqo

end OMA.Erdos1052Z11LeastAfter10307263
