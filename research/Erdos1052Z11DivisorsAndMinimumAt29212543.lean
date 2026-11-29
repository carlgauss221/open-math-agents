import Erdos1052Z11NextCandidatesAfter1331923
import Erdos1052Z11Exclude7496191MinimumAt493567Third
import Erdos1052Z11Exclude5722111At493567Third
import Erdos1052Z11FurtherDivisorWithout10307263
import Erdos1052Z11NextMinimumAfter29212543

namespace OMA.Erdos1052Z11DivisorsAndMinimumAt29212543

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum (core)
open OMA.Erdos1052Z11Without240283 (required_core_addition_of_balance)
open OMA.Erdos1052Z11Required46137211Without10307263 (required_46137211_of_balance)
open OMA.Erdos1052Z11FurtherDivisorWithout10307263 (required_further_divisor_of_balance)
open OMA.Erdos1052Z11NextUpperAfter7496191 (coreWith749)
open OMA.Erdos1052Z11NextMinimumAfter29212543 (coreWith292 least_further_cases_of_balance)
open OMA.Erdos1052Z11Exclude7855711At493567Third (impossible_of_7855711_of_balance)
open OMA.Erdos1052Z11Exclude7496191MinimumAt493567Third (impossible_of_7496191_minimum)
open OMA.Erdos1052Z11Exclude5722111At493567Third (impossible_of_5722111_of_balance)
open OMA.Erdos1052Z11NextCandidatesAfter1331923 (candidates least_additional_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 8192

/-- In the branch with 493567 third and 29212543 the next prime outside the enlarged core,
46137211 and one of 77948683 and 92274421 divide n. The next least prime is
29938303, if present, or 46137211. -/
theorem required_divisors_and_next_minimum {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm14 : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n)
    (h1783 : 1783 ∣ n) (h1933 : 1933 ∣ n) (h240283 : ¬ 240283 ∣ n)
    (h30271 : 30271 ∣ n) (h228223 : 228223 ∣ n) (h493567 : 493567 ∣ n)
    (h524287 : 524287 ∣ n) (h1048573 : 1048573 ∣ n) (hNo5409181 : ¬ 5409181 ∣ n)
    (h29212543 : 29212543 ∣ n) (hNo10307263 : ¬ 10307263 ∣ n)
    (hNext : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWith749 → 29212543 ≤ p)
    (hThird : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ core →
      p ≠ 228223 → 493567 ≤ p) :
    46137211 ∣ n ∧ (77948683 ∣ n ∨ 92274421 ∣ n) ∧
      ∃ p, p ∈ OMA.Erdos1052Z11NextMinimumAfter29212543.candidates ∧ p ∣ n ∧
        ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith292 → p ≤ q := by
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
  have h292 : 29212543 ∈ P := hmem (by norm_num) (by decide) (by decide) h29212543
  have hNo103 : 10307263 ∉ P := fun h => hNo10307263 (hpd h)
  have hNextP (p : ℕ) (hp : p ∈ P) (hOut : p ∉ coreWith749) : 29212543 ≤ p := by
    have hNo11 : p ≠ 11 := by simpa using (Finset.mem_filter.mp hp).2
    exact hNext p (hP p hp).1 (hP p hp).2 hNo11 (hpd hp) hOut
  have h461 := required_46137211_of_balance hP E hm4 he4 hNo13 hCore17 hp hNo540
    hNo103 hThirdP
  have hMore := (required_further_divisor_of_balance hP E hm4 he4 hNo13 hCore17 hp hNo540
    hNo103 hThirdP).imp hpd hpd
  obtain ⟨p, hp, _, hCand, hMin⟩ :=
    least_further_cases_of_balance hP E hm4 he4 hNo13 hCore17 hp hNo540 h292
      hNo103 hNextP hThirdP
  refine ⟨hpd h461, hMore, p, hCand, hpd hp, ?_⟩
  intro q hq hq2 hq11 hqd hOut
  exact hMin q (hmem hq hq2 hq11 hqd) hOut

end OMA.Erdos1052Z11DivisorsAndMinimumAt29212543
