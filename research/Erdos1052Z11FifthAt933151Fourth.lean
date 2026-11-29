import Erdos1052Z11Require1048573At933151Fourth
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FifthAt933151Fourth

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum (core)
open OMA.Erdos1052Z11Without240283 (required_core_addition_of_balance)
open OMA.Erdos1052Z11Required524287At228223Second (required_524287_of_228223_second)
open OMA.Erdos1052Z11SmallPrimesAfter228223And524287
  (enlargedCore additional_below_1500000 candidates candidates_with_241_unique)
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

private theorem prime228223 : (228223 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide)
    [2, 3, 3, 31, 409] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime933151 : (933151 : ℕ).Prime := by
  have ha : (6221 : ℕ).Prime := by
    apply prime_of_lucas_list (a := 3) (fuel := 13) (by decide)
      [2, 2, 5, 311] (by decide) _ (by decide) (by decide)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide)
    [2, 3, 5, 5, 6221] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ha | decide

/-- When the first four additional simple prime divisors are
30271, 228223, 524287 and 933151, the fifth is 1048573. -/
theorem fifth_minimum {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm14 : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n)
    (h1783 : 1783 ∣ n) (h1933 : 1933 ∣ n) (h240283 : ¬ 240283 ∣ n)
    (h30271 : 30271 ∣ n) (h228223 : 228223 ∣ n) (hNo493567 : ¬ 493567 ∣ n)
    (h933151 : 933151 ∣ n)
    (hMin : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ core → 228223 ≤ p) 
    (hMinFourth : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ enlargedCore →
      933151 ≤ p) :
    1048573 ∣ n ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ enlargedCore →
        p ≠ 933151 → 1048573 ≤ p := by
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
  have h228 := hmem prime228223 (by decide) (by decide) h228223
  have hNo240 : 240283 ∉ P := fun hp => h240283 (hpd hp)
  have hNo493 : 493567 ∉ P := fun hp => hNo493567 (hpd hp)
  have h933151P := hmem prime933151 (by decide) (by decide) h933151
  have hMinFourthP (p : ℕ) (hp : p ∈ P) (hOut : p ∉ enlargedCore) : 933151 ≤ p :=
    hMinFourth p (hP p hp).1 (hP p hp).2 (by simpa using (Finset.mem_filter.mp hp).2) (hpd hp) hOut
  have h1048573P :=
    OMA.Erdos1052Z11Require1048573At933151Fourth.required_of_balance
      hP E hm4 he4 hNo13 hLargeCore h228 hNo240 hNo493 h933151P hMinP hMinFourthP
  refine ⟨hpd h1048573P, ?_⟩
  intro p hp hp2 hp11 hpn hOut hNe
  by_contra! hsmall
  have hpP := hmem hp hp2 hp11 hpn
  have hCand := additional_below_1500000 hP E hm4 he4 hNo13 hLargeCore hNo240
    h228 hNo493 hMinP hpP hOut (hsmall.trans (by decide : 1048573 < 1500000))
  simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hCand
  rcases hCand with heq | heq | heq | heq | heq | heq | heq
  · exact (by decide : ¬ 933151 ≤ 676147) (heq ▸ hMinFourthP p hpP hOut)
  · exact hNe heq
  · exact hNe (candidates_with_241_unique hP E hpP h933151P (Or.inr (Or.inl heq)) (Or.inl rfl))
  · exact (Nat.ne_of_lt hsmall) heq
  · exact (by decide : ¬ (1283083 : ℕ) < 1048573) (heq ▸ hsmall)
  · exact (by decide : ¬ (1331923 : ℕ) < 1048573) (heq ▸ hsmall)
  · exact (by decide : ¬ (1352293 : ℕ) < 1048573) (heq ▸ hsmall)

end OMA.Erdos1052Z11FifthAt933151Fourth
