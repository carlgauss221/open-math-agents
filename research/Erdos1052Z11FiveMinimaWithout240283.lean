import Erdos1052Z11ExcludeLargeMinimaWithout240283

namespace OMA.Erdos1052Z11FiveMinimaWithout240283

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.Erdos1052Z11ExcludeLargeMinimaWithout240283 (impossible_of_minimum)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 8192

def candidates : Finset ℕ := {30271, 58321, 82903, 117127, 131071}

/-- The least simple prime outside the core has one of five values with
1783 present and 240283 absent. -/
theorem candidate_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm14 : 14 ≤ m) (he6 : 6 ≤ e)
    (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) (he4 : e % 4 = 2)
    (h13 : 13 ∉ P) (h127 : 127 ∈ P) (h223 : 223 ∈ P) (h241 : 241 ∈ P)
    (h1783 : 1783 ∈ P) (h1933 : 1933 ∈ P) (h240283 : 240283 ∉ P) :
    core ⊆ P ∧ ∃ p ∈ P, p ∈ candidates ∧ ∀ q ∈ P, q ∉ core → p ≤ q := by
  obtain ⟨hC, p, hp, hCases, hMin⟩ := OMA.Erdos1052Z11SmallWithout240283.candidate_of_balance
    hP E hm14 he6 hm4 hm28 he4 h13 h127 h223 h241 h1783 h1933 h240283
  refine ⟨hC, p, hp, ?_, hMin⟩
  by_contra hn
  have hLarge : p = 153337 ∨ p = 166237 ∨ p = 228223 := by
    simp only [OMA.Erdos1052Z11SmallWithout240283.candidates,
      Finset.mem_insert, Finset.mem_singleton] at hCases
    simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hn
    tauto
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  have hm22 : 22 ≤ m := by
    by_contra! hsmall
    have hm18 : m = 18 := by omega
    exact h13 ((facts hP hK E).2.1 13 (by decide) (by decide) (by decide)
      (hm18.symm ▸ (by decide : 13 ∣ 2 ^ 18 + 1)))
  exact impossible_of_minimum hP E hm22 he6 hm4 he4 hC h240283 hp hMin hLarge

/-- In H1 of the 1933 reduction, with 1783 present and 240283 absent,
43 divides n and its least additional simple prime lies in the five-element list. -/
theorem least_additional_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm14 : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n)
    (h1783 : 1783 ∣ n) (h1933 : 1933 ∣ n) (h240283 : ¬ 240283 ∣ n) :
    43 ∣ n ∧ ∃ p ∈ candidates, p ∣ n ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ core → p ≤ q := by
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
  obtain ⟨hC, p, hp, hc, hMin⟩ := candidate_of_balance hP E hm14 he6 hm4 hm28 he4
    (fun hp => h13 (hpd hp)) (hmem (by decide) (by decide) (by decide) h127)
    (hmem (by decide) (by decide) (by decide) h223)
    (hmem (by decide) (by decide) (by decide) h241)
    (hmem (by decide) (by decide) (by decide) h1783)
    (hmem (by decide) (by decide) (by decide) h1933)
    (fun hp => h240283 (hpd hp))
  exact ⟨hpd (hC (by decide : 43 ∈ core)), p, hc, hpd hp,
    fun q hq hq2 hq11 hqd hqOut => hMin q (hmem hq hq2 hq11 hqd) hqOut⟩

end OMA.Erdos1052Z11FiveMinimaWithout240283
