import Erdos1052Z11FifthAfter676147At228223Second
import Erdos1052Z11Exclude979423At228223Second
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FifthCasesAfter676147

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum (core)
open OMA.Erdos1052Z11Without240283 (required_core_addition_of_balance)
open OMA.Erdos1052Z11Required524287At228223Second (required_524287_of_228223_second)
open OMA.Erdos1052Z11FourthAt228223Second (coreWith524287)
open OMA.Erdos1052Z11FifthAfter676147At228223Second (coreAfter676147 fifth_exists_below)
open OMA.Erdos1052Z11Exclude979423At228223Second (exclude_979423)
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open OMA.Erdos1052Z11SmallPrimesAfter228223And524287 (additional_below_1500000 candidates)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

private theorem prime676147 : Nat.Prime 676147 := by
  have hAux : (112691 : ℕ).Prime := by
    apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
      [2, 5, 59, 191] (by decide) _ (by decide) (by decide)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  apply prime_of_lucas_list (a := 14) (fuel := 20) (by decide)
    [2, 3, 112691] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact Nat.prime_two
  · decide
  · exact hAux

/-- In the branch with 30271, 228223, 524287 and 676147 as the first four
additional simple primes, the fifth is one of the four listed primes. -/
theorem fifth_additional_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm14 : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n)
    (h1783 : 1783 ∣ n) (h1933 : 1933 ∣ n) (h240283 : ¬ 240283 ∣ n)
    (h30271 : 30271 ∣ n) (h228223 : 228223 ∣ n) (hNo493567 : ¬ 493567 ∣ n) (h676147 : 676147 ∣ n)
    (hMin : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ core → 228223 ≤ p) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p ∉ coreAfter676147 ∧
      (p = 933151 ∨ p = 1048573 ∨ p = 1283083 ∨ p = 1331923) ∧
      ∀ q, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreAfter676147 → p ≤ q := by
  classical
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
  have hNo240 : 240283 ∉ P := fun hp => h240283 (hpd hp)
  have hNo493 : 493567 ∉ P := fun hp => hNo493567 (hpd hp)
  have h676 := hmem prime676147 (by decide) (by decide) h676147
  have hNo979 := exclude_979423 hP E hm4 he4 hNo13 hLargeCore h228 h524 hMinP
  obtain ⟨a, haP, haOut, haHi⟩ := fifth_exists_below hP E hm4 he4 hLargeCore h228 h524 h676
  have hExists : ∃ p, p ∈ P ∧ p ∉ coreAfter676147 := ⟨a, haP, haOut⟩
  let p := Nat.find hExists
  obtain ⟨hp, hpOut⟩ := Nat.find_spec hExists
  have hLeast (q : ℕ) (hq : q ∈ P) (hqOut : q ∉ coreAfter676147) : p ≤ q :=
    Nat.find_min' hExists ⟨hq, hqOut⟩
  have hpHi : p < 1331924 := (hLeast a haP haOut).trans_lt haHi
  have hpOut' : p ∉ coreWith524287 := fun hc => hpOut (Finset.mem_insert_of_mem hc)
  have hCand := additional_below_1500000 hP E hm4 he4 hNo13 hLargeCore hNo240
    h228 hNo493 hMinP hp hpOut' (hpHi.trans (by decide))
  have hCases : p = 933151 ∨ p = 1048573 ∨ p = 1283083 ∨ p = 1331923 := by
    simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hCand
    rcases hCand with eq | eq | eq | eq | eq | eq | eq
    · exact (hpOut (eq.symm ▸ (by decide +kernel : 676147 ∈ coreAfter676147))).elim
    · exact Or.inl eq
    · exact (hNo979 (eq ▸ hp)).elim
    · exact Or.inr (Or.inl eq)
    · exact Or.inr (Or.inr (Or.inl eq))
    · exact Or.inr (Or.inr (Or.inr eq))
    · exact ((by decide +kernel : ¬ (1352293 : ℕ) < 1331924) (eq ▸ hpHi)).elim
  exact ⟨p, (hP p hp).1, hpd hp, hpOut, hCases,
    fun q hq hq2 hq11 hqn hqOut => hLeast q (hmem hq hq2 hq11 hqn) hqOut⟩

end OMA.Erdos1052Z11FifthCasesAfter676147
