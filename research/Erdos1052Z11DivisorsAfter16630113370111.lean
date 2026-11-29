import Erdos1052Z11SupportedSieveAfterCore39
import Erdos1052Z11DivisorsAfterFirstPairCore36
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DivisorsAfter16630113370111

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11AfterMissing1714871047 (coreThroughTwelfth ordered_divisors_and_cutoff)
open OMA.Erdos1052Z11DivisorsAfterCore33 (coreThroughTwelfth_primes)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (coreWithFirstPair)
open OMA.Erdos1052Z11SupportedSieveAfterCore39 (coreWith16630113370111 interval_cases_of_balance)
open OMA.Erdos1052Z11DivisorsAfterFirstPairCore36 (further_ge_after_candidate_of_balance)
open OMA.Erdos1052Z11SourceSupportAtCore33 (unique_simple_source_of_mod_four)
open OMA.Erdos1052Z11CloseFourth907039141 (fourth_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private prime16240345087 prime27437936767 from Erdos1052Z11DivisorsAfterCore33
open private prime165030587263 from Erdos1052Z11UniqueSourcesAtCore33
open private prime1965081755647 prime2078764168447 factors_in_core_of_lt_twice_floor
  from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private prime16630113370111 from Erdos1052Z11DivisorsAfterFirstPairCore36
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def coreWith237406436816383 : Finset ℕ := insert 237406436816383 coreWith16630113370111

theorem coreWith237406436816383_card : coreWith237406436816383.card = 40 := by decide +kernel

private theorem prime237406436816383 : (237406436816383 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 48) (by decide)
    [2, 3, 3, 359, 252617, 145433] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- First interval for prime divisors outside the 39-prime core. -/
theorem cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWith16630113370111 ⊆ P)
    (hp : p ∈ P) (hout : p ∉ coreWith16630113370111) :
    237406436816383 ≤ p ∧ (p ≤ 337072452383356 → p = 237406436816383) := by
  have hFloor (q : ℕ) (hq : q ∈ P) (hOut : q ∉ coreWith16630113370111) : 168536226191679 ≤ q :=
    further_ge_after_candidate_of_balance hP E
      (fun _ hqCore => hCore (Finset.mem_insert_of_mem hqCore)) (by decide)
      (hCore (Finset.mem_insert_self _ _)) hq hOut
  have hCases (hHi : p ≤ 337072452383356) : p = 237406436816383 := by
    have hFac := factors_in_core_of_lt_twice_floor hP E hFloor hp
      ((Nat.succ_le_succ hHi).trans_lt (by decide : 337072452383357 < 2 * 168536226191679))
    exact interval_cases_of_balance hP E hm4 he4 hCore hp hout hFac (hFloor p hp hout) hHi
  refine ⟨?_, hCases⟩
  by_cases hHi : p ≤ 337072452383356
  · exact (hCases hHi).symm ▸ (le_rfl : 237406436816383 ≤ 237406436816383)
  · exact (by decide : 237406436816383 ≤ 337072452383356).trans (Nat.le_of_lt (lt_of_not_ge hHi))

/-- The simple supplier of the newly required 39th prime exists and exceeds the first interval. -/
theorem unique_source_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWith16630113370111 ⊆ P) :
    ∃! p : ℕ, p ∈ P ∧ 16630113370111 ∣ p + 1 ∧ 337072452383357 ≤ p := by
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := unique_simple_source_of_mod_four hP E
    (hCore (Finset.mem_insert_self _ _)) (by decide) (by decide) (by omega) (by omega)
  refine ⟨p, ⟨hp, hd, ?_⟩, fun q hq => hu q ⟨hq.1, hq.2.1⟩⟩
  have hNoCore : ∀ q ∈ coreWith16630113370111, ¬ 16630113370111 ∣ q + 1 := by decide +kernel
  have hout : p ∉ coreWith16630113370111 := fun h => hNoCore p h hd
  by_contra h
  have hHi : p ≤ 337072452383356 := Nat.le_of_lt_succ (lt_of_not_ge h)
  have hEq := (cases_of_balance hP E hm4 he4 hCore hp hout).2 hHi
  exact (by decide : ¬ 16630113370111 ∣ 237406436816383 + 1) (hEq ▸ hd)

/-- Reconstruct the 39 required simple primes from the hypotheses on n. -/
theorem core_subset_of_conditions {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hNo1714 : ¬ 1714871047 ∣ n)
    (h1624 : 16240345087 ∣ n) (h2743 : 27437936767 ∣ n) (h165 : 165030587263 ∣ n)
    (h1965 : 1965081755647 ∣ n) (h2078 : 2078764168447 ∣ n) (h1663 : 16630113370111 ∣ n) :
    coreWith16630113370111 ⊆ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ)) := by
  have hn := h.2.ne'
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  obtain ⟨h738, _, _, _⟩ := fourth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  have hD33 := (ordered_divisors_and_cutoff h hS hm4 he4 hD h779 h870 h453 hThird hNo1714).2.1
  have hCore33 : coreThroughTwelfth ⊆ P := by
    intro q hq
    obtain ⟨hqPrime, hq2, hq11⟩ := coreThroughTwelfth_primes h738 hq
    exact hmem hqPrime hq2 hq11 (hD33 q hq)
  have hPair : coreWithFirstPair ⊆ P :=
    Finset.insert_subset (hmem prime1965081755647 (by decide) (by decide) h1965)
      (Finset.insert_subset (hmem prime2078764168447 (by decide) (by decide) h2078)
        (Finset.insert_subset (hmem prime165030587263 (by decide) (by decide) h165)
          (Finset.insert_subset (hmem prime27437936767 (by decide) (by decide) h2743)
            (Finset.insert_subset (hmem prime16240345087 (by decide) (by decide) h1624) hCore33))))
  exact Finset.insert_subset (hmem prime16630113370111 (by decide) (by decide) h1663) hPair

/-- The first interval, two conditional lower bounds, and the unique source on n. -/
theorem cases_cutoffs_and_source {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hNo1714 : ¬ 1714871047 ∣ n)
    (h1624 : 16240345087 ∣ n) (h2743 : 27437936767 ∣ n) (h165 : 165030587263 ∣ n)
    (h1965 : 1965081755647 ∣ n) (h2078 : 2078764168447 ∣ n) (h1663 : 16630113370111 ∣ n) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWith16630113370111 →
      237406436816383 ≤ p ∧ (p ≤ 337072452383356 → p = 237406436816383)) ∧
    (¬ 237406436816383 ∣ n → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n →
      p ∉ coreWith16630113370111 → 337072452383357 ≤ p) ∧
    (237406436816383 ∣ n → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n →
      p ∉ coreWith237406436816383 → 580970851863398 ≤ p) ∧
    (∃! p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ∣ n ∧ 16630113370111 ∣ p + 1 ∧ 337072452383357 ≤ p) := by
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
  have hCore : coreWith16630113370111 ⊆ P := core_subset_of_conditions h hS hm4 he4 hD h779 h870
    h453 hThird hNo1714 h1624 h2743 h165 h1965 h2078 h1663
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hp2 hp11 hd hout
    exact cases_of_balance hP E hm4 he4 hCore (hmem hp hp2 hp11 hd) hout
  · intro hNo p hp hp2 hp11 hd hout
    by_contra h
    have hHi : p ≤ 337072452383356 := Nat.le_of_lt_succ (lt_of_not_ge h)
    exact hNo (((cases_of_balance hP E hm4 he4 hCore (hmem hp hp2 hp11 hd) hout).2 hHi) ▸ hd)
  · intro hYes p hp hp2 hp11 hd hout
    have hCore40 : coreWith237406436816383 ⊆ P :=
      Finset.insert_subset (hmem prime237406436816383 (by decide) (by decide) hYes) hCore
    exact lower_bound_of_extension hP E hCore40 (by decide +kernel) (hmem hp hp2 hp11 hd) hout
  · obtain ⟨p, ⟨hpP, hd, hLo⟩, hu⟩ := unique_source_of_balance hP E hm4 he4 hCore
    have hp11 : p ≠ 11 := by simpa using (Finset.mem_filter.mp hpP).2
    refine ⟨p, ⟨(hP p hpP).1, (hP p hpP).2, hp11, hpd hpP, hd, hLo⟩, ?_⟩
    intro q hq
    obtain ⟨hqPrime, hq2, hq11, hqn, hqd, hqLo⟩ := hq
    exact hu q ⟨hmem hqPrime hq2 hq11 hqn, hqd, hqLo⟩

end OMA.Erdos1052Z11DivisorsAfter16630113370111
