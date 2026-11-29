import Erdos1052Z11IntervalAfter119002003
import Erdos1052Z11LeastAfter10307263
import Erdos1052Z11NextUpperAfter119002003
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LeastAfter119002003

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11IntervalAfter119002003 (coreWith119 candidates)
open OMA.Erdos1052Z11SieveAfter10307263 (source1933_cases_above_87093247_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16384

/-- If 119002003 is least outside the core, the next least simple prime is
252706303 or 253755391. -/
theorem least_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h119 : 119002003 ∈ P) (hLeast : ∀ p ∈ P, p ∉ coreWith103 → 119002003 ≤ p) :
    ∃ p ∈ candidates, p ∈ P ∧ p ∉ coreWith119 ∧ ∀ q ∈ P, q ∉ coreWith119 → p ≤ q := by
  have hSmall : ∃ p ∈ P, p ∉ coreWith119 ∧ p < 253755392 := by
    by_contra h
    have hFar (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith103)
        (hne : p ≠ 119002003) : 253755392 ≤ p := by
      by_contra! hlt
      have hpout : p ∉ coreWith119 := by
        intro hpC
        exact (Finset.mem_insert.mp hpC).elim hne hout
      exact h ⟨p, hp, hpout, hlt⟩
    have hSource (p : ℕ) (hp : p ∈ P) (hd : 1933 ∣ p + 1) :
        p = 348372991 ∨ 2100000000 ≤ p :=
      source1933_cases_above_87093247_of_balance hP E hm4 he4 hC
        (fun q hq hout => (by decide : 87093248 ≤ 119002003).trans (hLeast q hq hout)) hp hd
    exact OMA.Erdos1052Z11NextUpperAfter119002003.impossible_all_further_far
      hP E hm4 he4 hC h119 hFar hSource
  exact OMA.Erdos1052Z11IntervalAfter119002003.least_cases_of_balance hP E hm4 he4 hC hLeast hSmall

private theorem prime2833381 : Nat.Prime 2833381 := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide)
    [2, 2, 3, 3, 3, 3, 3, 5, 11, 53] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime119002003 : Nat.Prime 119002003 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide)
    [2, 3, 7, 2833381] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime2833381

/-- The two alternatives for the next least simple prime divisor hold on the integer itself. -/
theorem least_divisor_cases {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h119 : 119002003 ∣ n)
    (hLeast : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWith103 → 119002003 ≤ q) :
    ∃ p ∈ candidates, p.Prime ∧ p ∣ n ∧ p ∉ coreWith119 ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith119 → p ≤ q := by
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
  have hmin (q : ℕ) (hq : q ∈ P) (hqo : q ∉ coreWith103) : 119002003 ≤ q := by
    have hq11 : q ≠ 11 := by simpa using (Finset.mem_filter.mp hq).2
    exact hLeast q (hP q hq).1 (hP q hq).2 hq11 (hpd hq) hqo
  obtain ⟨p, hpc, hp, hpo, hnext⟩ := least_cases_of_balance hP E hm4 he4 hC
    (hmem prime119002003 (by decide) (by decide) h119) hmin
  refine ⟨p, hpc, (hP p hp).1, hpd hp, hpo, ?_⟩
  intro q hq hq2 hq11 hqd hqo
  exact hnext q (hmem hq hq2 hq11 hqd) hqo

end OMA.Erdos1052Z11LeastAfter119002003
