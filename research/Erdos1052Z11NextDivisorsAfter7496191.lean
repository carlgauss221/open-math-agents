import Erdos1052Z11NextCandidatesAfter1331923
import Erdos1052Z11Exclude7496191MinimumAt493567Third
import Erdos1052Z11Exclude5722111At493567Third
import Erdos1052Z11NextCandidatesAfter7496191

namespace OMA.Erdos1052Z11NextDivisorsAfter7496191

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum (core)
open OMA.Erdos1052Z11Without240283 (required_core_addition_of_balance)
open OMA.Erdos1052Z11Required7496191After2704591 (required_7496191_without_5409181_of_balance)
open OMA.Erdos1052Z11Exclude7855711At493567Third (impossible_of_7855711_of_balance)
open OMA.Erdos1052Z11Exclude7496191MinimumAt493567Third (impossible_of_7496191_minimum)
open OMA.Erdos1052Z11Exclude5722111At493567Third (impossible_of_5722111_of_balance)
open OMA.Erdos1052Z11NextCandidatesAfter1331923 (candidates least_additional_cases_of_balance)
open OMA.Erdos1052Z11NextUpperAfter7496191 (coreWith749)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 8192

/-- With 493567 third, 1048573 present and 5409181 absent, 7496191 divides n.
The least simple odd divisor outside the enlarged core is one of three listed primes. -/
theorem required_7496191_and_least_further_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm14 : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n)
    (h1783 : 1783 ∣ n) (h1933 : 1933 ∣ n) (h240283 : ¬ 240283 ∣ n)
    (h30271 : 30271 ∣ n) (h228223 : 228223 ∣ n) (h493567 : 493567 ∣ n)
    (h524287 : 524287 ∣ n) (h1048573 : 1048573 ∣ n) (hNo5409181 : ¬ 5409181 ∣ n)
    (hThird : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ core →
      p ≠ 228223 → 493567 ≤ p) :
    7496191 ∣ n ∧ ∃ q ∈ OMA.Erdos1052Z11NextCandidatesAfter7496191.candidates, q ∣ n ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ n → r ∉ coreWith749 → q ≤ r := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hpd {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hNo13 : 13 ∉ P := fun hp => h13 (hpd hp)
  obtain ⟨hC, _⟩ := required_core_addition_of_balance hP E hm14 he6 hm4 hm28 he4 hNo13
    (hmem (by decide) (by decide) (by decide) h127)
    (hmem (by decide) (by decide) (by decide) h223)
    (hmem (by decide) (by decide) (by decide) h241)
    (hmem (by decide) (by decide) (by decide) h1783)
    (hmem (by decide) (by decide) (by decide) h1933)
    (fun hp => h240283 (hpd hp))
  have hLargeCore : core ⊆ P :=
    Finset.insert_subset (hmem (by norm_num) (by decide) (by decide) h30271) hC
  have hCore16 : OMA.Erdos1052Z11After493567Third.core ⊆ P :=
    Finset.insert_subset (hmem (by norm_num) (by decide) (by decide) h524287)
      (Finset.insert_subset (hmem (by norm_num) (by decide) (by decide) h493567)
        (Finset.insert_subset (hmem (by norm_num) (by decide) (by decide) h228223) hLargeCore))
  have hThirdP (p : ℕ) (hp : p ∈ P) (hOut : p ∉ core) (hNe : p ≠ 228223) : 493567 ≤ p := by
    have hNo11 : p ≠ 11 := by simpa using (Finset.mem_filter.mp hp).2
    exact hThird p (hP p hp).1 (hP p hp).2 hNo11 (hpd hp) hOut hNe
  have hCore17 : OMA.Erdos1052Z11After1048573At493567Third.core ⊆ P :=
    Finset.insert_subset (hmem (by norm_num) (by decide) (by decide) h1048573) hCore16
  obtain ⟨p, hp, _, hc, hLeast⟩ :=
    least_additional_cases_of_balance hP E hm4 he4 hNo13 hCore17 hThirdP
  have hc' : p = 2704591 := by
    simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rfl
    · exact (impossible_of_5722111_of_balance hP E hm4 he4 hNo13 hCore17 hp hThirdP).elim
    · exact (impossible_of_7496191_minimum hP E hm4 he4 hNo13 hCore17 hLeast hThirdP).elim
    · exact (impossible_of_7855711_of_balance hP E hm4 he4 hNo13 hCore17 hp hThirdP).elim
  subst p
  have hNo540 : 5409181 ∉ P := fun h => hNo5409181 (hpd h)
  have h749 := required_7496191_without_5409181_of_balance hP E hm4 he4 hNo13 hCore17 hp
    hNo540 hThirdP
  obtain ⟨q, hq, _, hqCandidate, hqMin⟩ :=
    OMA.Erdos1052Z11NextCandidatesAfter7496191.least_additional_cases_of_balance
      hP E hm4 he4 hNo13 hCore17 hp hNo540 hThirdP
  refine ⟨hpd h749, q, hqCandidate, hpd hq, ?_⟩
  intro r hrPrime hr2 hr11 hrd hrOut
  exact hqMin r (hmem hrPrime hr2 hr11 hrd) hrOut

end OMA.Erdos1052Z11NextDivisorsAfter7496191
