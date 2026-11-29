import Erdos1052Z11LeastAfter10307263
import Erdos1052Z11Required348372991At253755391
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NextAfter253755391

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11SieveAfter10307263 (source1933_cases_of_balance further_ge_after_253755391_of_balance)
open OMA.Erdos1052Z11Required348372991At253755391 (required_348372991_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16384

private theorem prime253755391 : Nat.Prime 253755391 := by
  apply prime_of_lucas_list (a := 17) (fuel := 28) (by decide)
    [2, 3, 5, 7, 751, 1609] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- After the least simple divisor 253755391, the next is 348372991.
It is the unique simple source of 1933. -/
theorem next_divisor_of_unitary_perfect {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h253 : 253755391 ∣ n)
    (hLeast : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWith103 → 253755391 ≤ q) :
    348372991 ∣ n ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ insert 253755391 coreWith103 → 348372991 ≤ q) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → 1933 ∣ q + 1 → q = 348372991) := by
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
  have hFar (q : ℕ) (hq : q ∈ P) (hqOut : q ∉ coreWith103) : 253755391 ≤ q := by
    have hq11 : q ≠ 11 := by simpa using (Finset.mem_filter.mp hq).2
    exact hLeast q (hP q hq).1 (hP q hq).2 hq11 (hpd hq) hqOut
  have h348 := required_348372991_of_balance hP E hm4 he4 hC
    (hmem prime253755391 (by decide) (by decide) h253) hFar
    (fun q hq hs => source1933_cases_of_balance hP E hm4 he4 hC hFar hq hs)
  refine ⟨hpd h348, ?_, ?_⟩
  · intro q hq hq2 hq11 hqd hqo
    exact further_ge_after_253755391_of_balance hP E hm4 he4 hC hFar (hmem hq hq2 hq11 hqd) hqo
  · intro q hq hq2 hq11 hqd hsrc
    have hUnique := (facts hP (supported_eleven (e := n.factorization 11)) E).2.2.1
    exact hUnique 1933 (by decide) (by decide) (by decide) q (hmem hq hq2 hq11 hqd)
      348372991 h348 hsrc (by decide)

end OMA.Erdos1052Z11NextAfter253755391
