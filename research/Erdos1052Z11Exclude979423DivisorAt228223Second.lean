import Erdos1052Z11Exclude979423At228223Second
import Erdos1052Z11NextAfter30271And228223
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Exclude979423DivisorAt228223Second

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum (core)
open OMA.Erdos1052Z11Without240283 (required_core_addition_of_balance)
open OMA.Erdos1052Z11Required524287At228223Second (required_524287_of_228223_second)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

open OMA.Erdos1052Z11Exclude979423At228223Second (exclude_979423)
open OMA.Erdos1052Z11FourthAt228223Second (coreWith524287)
open OMA.Erdos1052Z11NextAfter30271And228223 (fourth_additional_cases)
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 8192

private theorem prime979423 : Nat.Prime 979423 := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 3, 239, 683] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

/-- When 30271 and 228223 are the first two additional simple prime
divisors of a candidate for H1, 979423 cannot divide it. -/
theorem exclude_979423_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm14 : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n)
    (h1783 : 1783 ∣ n) (h1933 : 1933 ∣ n) (h240283 : ¬ 240283 ∣ n)
    (h30271 : 30271 ∣ n) (h228223 : 228223 ∣ n)
    (hMin : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ core → 228223 ≤ p) :
    ¬ 979423 ∣ n := by
  intro h979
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
  have hMinP (p : ℕ) (hp : p ∈ P) (hOut : p ∉ core) : 228223 ≤ p := by
    have hNo11 : p ≠ 11 := by simpa using (Finset.mem_filter.mp hp).2
    exact hMin p (hP p hp).1 (hP p hp).2 hNo11 (hpd hp) hOut
  have h228 := hmem (by norm_num : Nat.Prime 228223) (by decide) (by decide) h228223
  have h524 := required_524287_of_228223_second hP E hm4 he4 hNo13 hLargeCore h228 hMinP
  exact exclude_979423 hP E hm4 he4 hNo13 hLargeCore h228 h524 hMinP
    (hmem prime979423 (by decide) (by decide) h979)

/-- Once the shared 979423 source is excluded, three cases remain for
the fourth additional simple prime when 493567 does not divide n. -/
theorem fourth_three_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm14 : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n)
    (h1783 : 1783 ∣ n) (h1933 : 1933 ∣ n) (h240283 : ¬ 240283 ∣ n)
    (h30271 : 30271 ∣ n) (h228223 : 228223 ∣ n) (hNo493567 : ¬ 493567 ∣ n)
    (hMin : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ core → 228223 ≤ p) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p ∉ coreWith524287 ∧
      (p = 676147 ∨ p = 933151 ∨ p = 1048573) ∧
      ∀ q, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith524287 → p ≤ q := by
  obtain ⟨p, hp, hd, hout, hcases, hleast⟩ :=
    fourth_additional_cases h hS he6 he4 hm14 hm4 hm28 h13 h127 h223 h241
      h1783 h1933 h240283 h30271 h228223 hNo493567 hMin
  refine ⟨p, hp, hd, hout, ?_, hleast⟩
  rcases hcases with eq | eq | eq | eq
  · exact Or.inl eq
  · exact Or.inr (Or.inl eq)
  · exact (exclude_979423_dvd h hS he6 he4 hm14 hm4 hm28 h13 h127 h223 h241
      h1783 h1933 h240283 h30271 h228223 hMin (eq ▸ hd)).elim
  · exact Or.inr (Or.inr eq)

end OMA.Erdos1052Z11Exclude979423DivisorAt228223Second
