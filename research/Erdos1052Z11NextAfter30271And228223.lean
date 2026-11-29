import Erdos1052Z11FourthAt228223Second

namespace OMA.Erdos1052Z11NextAfter30271And228223

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum (core)
open OMA.Erdos1052Z11Without240283 (required_core_addition_of_balance)
open OMA.Erdos1052Z11Required524287At228223Second (required_524287_of_228223_second)
open OMA.Erdos1052Z11FourthAt228223Second (coreWith524287 fourth_exists_below)
open OMA.Erdos1052Z11SmallPrimesAfter228223And524287 (additional_below_1500000 candidates)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

/-- If the first three additional simple prime divisors are 30271, 228223,
and 524287, the fourth is 676147, 933151, 979423 or 1048573. -/
theorem fourth_additional_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm14 : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n)
    (h1783 : 1783 ∣ n) (h1933 : 1933 ∣ n) (h240283 : ¬ 240283 ∣ n)
    (h30271 : 30271 ∣ n) (h228223 : 228223 ∣ n) (hNo493567 : ¬ 493567 ∣ n)
    (hMin : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ core → 228223 ≤ p) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p ∉ coreWith524287 ∧
      (p = 676147 ∨ p = 933151 ∨ p = 979423 ∨ p = 1048573) ∧
      ∀ q, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith524287 → p ≤ q := by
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
  obtain ⟨a, haP, haOut, haHi⟩ :=
    fourth_exists_below hP E hm4 he4 hNo13 hNo240 hLargeCore h228 h524
  have hExists : ∃ p, p ∈ P ∧ p ∉ coreWith524287 := ⟨a, haP, haOut⟩
  let p := Nat.find hExists
  obtain ⟨hp, hpOut⟩ := Nat.find_spec hExists
  have hLeast (q : ℕ) (hq : q ∈ P) (hqOut : q ∉ coreWith524287) : p ≤ q :=
    Nat.find_min' hExists ⟨hq, hqOut⟩
  have hpHi : p < 1048574 := (hLeast a haP haOut).trans_lt haHi
  have hCand := additional_below_1500000 hP E hm4 he4 hNo13 hLargeCore hNo240
    h228 hNo493 hMinP hp hpOut (hpHi.trans (by decide))
  have hCases : p = 676147 ∨ p = 933151 ∨ p = 979423 ∨ p = 1048573 := by
    simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hCand
    rcases hCand with eq | eq | eq | eq | eq | eq | eq
    · exact Or.inl eq
    · exact Or.inr (Or.inl eq)
    · exact Or.inr (Or.inr (Or.inl eq))
    · exact Or.inr (Or.inr (Or.inr eq))
    · exact ((by decide : ¬ (1283083 : ℕ) < 1048574) (eq ▸ hpHi)).elim
    · exact ((by decide : ¬ (1331923 : ℕ) < 1048574) (eq ▸ hpHi)).elim
    · exact ((by decide : ¬ (1352293 : ℕ) < 1048574) (eq ▸ hpHi)).elim
  exact ⟨p, (hP p hp).1, hpd hp, hpOut, hCases,
    fun q hq hq2 hq11 hqn hqOut => hLeast q (hmem hq hq2 hq11 hqn) hqOut⟩

end OMA.Erdos1052Z11NextAfter30271And228223
