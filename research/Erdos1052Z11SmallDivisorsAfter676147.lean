import Erdos1052Z11RequireSmallDivisorsAfter676147
import Erdos1052Z11FifthCasesAfter676147
import Erdos1052Z11DivisorsAfter676147
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallDivisorsAfter676147

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum (core)
open OMA.Erdos1052Z11Without240283 (required_core_addition_of_balance)
open OMA.Erdos1052Z11RequireSmallDivisorsAfter676147 (required_of_balance)
open private prime676147 from Erdos1052Z11FifthCasesAfter676147
open OMA.Erdos1052Z11Without240283 (required_core_addition_of_balance)
open OMA.Erdos1052Z11FourthAt228223Second (coreWith524287)
open OMA.Erdos1052Z11FifthAfter676147At228223Second (coreAfter676147 fifth_exists_below)
open OMA.Erdos1052Z11Exclude979423At228223Second (exclude_979423)
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

/-- The fourth simple prime 676147 requires at least one of the three listed divisors. -/
theorem required_small_divisors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm14 : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n)
    (h1783 : 1783 ∣ n) (h1933 : 1933 ∣ n) (h240283 : ¬ 240283 ∣ n)
    (h30271 : 30271 ∣ n) (h228223 : 228223 ∣ n) (hNo493567 : ¬ 493567 ∣ n) (h676147 : 676147 ∣ n)
    (hMin : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ core → 228223 ≤ p) :
    933151 ∣ n ∨ 1048573 ∣ n ∨ 1331923 ∣ n := by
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
  have hNo240 : 240283 ∉ P := fun hp => h240283 (hpd hp)
  have hNo493 : 493567 ∉ P := fun hp => hNo493567 (hpd hp)
  have h676 := hmem prime676147 (by decide +kernel) (by decide +kernel) h676147
  rcases required_of_balance hP E hm4 he4 hNo13 hLargeCore h228 hNo240 hNo493 h676 hMinP
    with h933 | h104 | h133
  · exact Or.inl (hpd h933)
  · exact Or.inr (Or.inl (hpd h104))
  · exact Or.inr (Or.inr (hpd h133))

/-- If neither 1048573 nor 1331923 occurs after 676147, both 933151 and 1352293 divide. -/
theorem required_alternatives {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm14 : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n)
    (h1783 : 1783 ∣ n) (h1933 : 1933 ∣ n) (h240283 : ¬ 240283 ∣ n)
    (h30271 : 30271 ∣ n) (h228223 : 228223 ∣ n) (hNo493567 : ¬ 493567 ∣ n) (h676147 : 676147 ∣ n)
    (hMin : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ core → 228223 ≤ p) :
    1048573 ∣ n ∨ 1331923 ∣ n ∨ (933151 ∣ n ∧ 1352293 ∣ n) := by
  by_cases h104 : 1048573 ∣ n
  · exact Or.inl h104
  by_cases h133 : 1331923 ∣ n
  · exact Or.inr (Or.inl h133)
  have hA := OMA.Erdos1052Z11DivisorsAfter676147.required_divisors
    h hS he6 he4 hm14 hm4 hm28 h13 h127 h223 h241 h1783 h1933 h240283 h30271 h228223
    hNo493567 h676147 hMin
  have hB := required_small_divisors
    h hS he6 he4 hm14 hm4 hm28 h13 h127 h223 h241 h1783 h1933 h240283 h30271 h228223
    hNo493567 h676147 hMin
  exact Or.inr (Or.inr ⟨hB.resolve_right (fun h => h.elim h104 h133),
    (hA.resolve_left h104).resolve_left h133⟩)

end OMA.Erdos1052Z11SmallDivisorsAfter676147
