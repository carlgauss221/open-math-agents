import Erdos1052Z11NextUpperAfter77948683
import Erdos1052Z11IntervalAfter119002003
import Erdos1052Z11LeastAfter10307263
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SecondAfter77948683

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11IntervalAfter119002003 (least_cases_above_of_balance)
open OMA.Erdos1052Z11NextUpperAfter77948683 (impossible_all_further_far)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 from Erdos1052Z11SourcesAt46137211

set_option maxRecDepth 16384

def coreWith779 : Finset ℕ := insert 77948683 coreWith103

def candidates : Finset ℕ := {87093247, 119002003, 252706303, 253755391}

/-- If 77948683 is least outside the core, there are four possible values for the second prime. -/
theorem second_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (hLeast : ∀ p ∈ P, p ∉ coreWith103 → 77948683 ≤ p) :
    ∃ p ∈ candidates, p ∈ P ∧ p ∉ coreWith779 ∧ ∀ q ∈ P, q ∉ coreWith779 → p ≤ q := by
  have hSmall : ∃ p ∈ P, p ∉ coreWith779 ∧ p < 253755392 := by
    by_contra! h
    apply impossible_all_further_far hP E hm4 he4 hC h779
    intro p hp hout hne
    exact h p hp (fun hmem => (Finset.mem_insert.mp hmem).elim hne hout)
  have hComposite : ¬ Nat.Prime (2 * 77948683 - 1) :=
    Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 155897365) (by decide) (by decide)
  have h := least_cases_above_of_balance hP E hm4 he4 hC (by decide) hComposite hLeast hSmall
  have hSet : OMA.Erdos1052Z11SieveAfter10307263.candidates.filter
      (fun q => 77948683 < q ∧ q < 253755392) = candidates := by decide
  rwa [hSet] at h

/-- The four alternatives for the second least simple divisor hold on the original integer. -/
theorem second_divisor_cases {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n)
    (hLeast : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWith103 → 77948683 ≤ q) :
    ∃ p ∈ candidates, p.Prime ∧ p ∣ n ∧ p ∉ coreWith779 ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith779 → p ≤ q := by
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
  have hmin (q : ℕ) (hq : q ∈ P) (hqo : q ∉ coreWith103) : 77948683 ≤ q := by
    have hq11 : q ≠ 11 := by simpa using (Finset.mem_filter.mp hq).2
    exact hLeast q (hP q hq).1 (hP q hq).2 hq11 (hpd hq) hqo
  obtain ⟨p, hpc, hp, hpo, hnext⟩ := second_cases_of_balance hP E hm4 he4 hC
    (hmem prime77948683 (by decide) (by decide) h779) hmin
  refine ⟨p, hpc, (hP p hp).1, hpd hp, hpo, ?_⟩
  intro q hq hq2 hq11 hqd hqo
  exact hnext q (hmem hq hq2 hq11 hqd) hqo

end OMA.Erdos1052Z11SecondAfter77948683
