import Erdos1052Z11OneSourceAt493567Third

namespace OMA.Erdos1052Z11OneDivisorAt493567Third

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum (core)
open OMA.Erdos1052Z11Without240283 (required_core_addition_of_balance)
open OMA.Erdos1052Z11OneSourceAt493567Third (exactly_one_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 8192

/-- In H1 with 493567 as the third additional prime and 524287 present,
exactly one of 676147 and 1048573 divides n. -/
theorem exactly_one_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm14 : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n)
    (h1783 : 1783 ∣ n) (h1933 : 1933 ∣ n) (h240283 : ¬ 240283 ∣ n)
    (h30271 : 30271 ∣ n) (h228223 : 228223 ∣ n) (h493567 : 493567 ∣ n)
    (h524287 : 524287 ∣ n)
    (hThird : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ core →
      p ≠ 228223 → 493567 ≤ p) :
    (676147 ∣ n ∧ ¬ 1048573 ∣ n) ∨ (¬ 676147 ∣ n ∧ 1048573 ∣ n) := by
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
  rcases exactly_one_of_balance hP E hm4 he4 hNo13 hCore16 hThirdP with
    ⟨h676, hNo104⟩ | ⟨hNo676, h104⟩
  · exact Or.inl ⟨hpd h676, fun h => hNo104 (hmem (by norm_num) (by decide) (by decide) h)⟩
  · exact Or.inr ⟨fun h => hNo676 (hmem (by norm_num) (by decide) (by decide) h), hpd h104⟩

end OMA.Erdos1052Z11OneDivisorAt493567Third
