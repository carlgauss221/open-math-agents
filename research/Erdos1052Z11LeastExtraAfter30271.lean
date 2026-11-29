import Erdos1052Z11SecondWith30271
import Erdos1052Z11SecondAfter30271

namespace OMA.Erdos1052Z11LeastExtraAfter30271

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum (core)
open OMA.Erdos1052Z11Without240283 (required_core_addition_of_balance)
open OMA.Erdos1052Z11SecondAfter30271 (second_additional_le_228223_of_balance)
open OMA.Erdos1052Z11SecondWith30271 (extendedCore exists_least_additional_cases candidate_below_524288)
open OMA.Erdos1052Z11CutoffsAfter30271 (other_ge_93875)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 8192

/-- With 30271 as the first simple prime outside the 1783 core, the next
is 117127, 131071, or 228223. -/
theorem second_minimum {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm14 : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n)
    (h1783 : 1783 ∣ n) (h1933 : 1933 ∣ n) (h240283 : ¬ 240283 ∣ n)
    (h30271 : 30271 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ∣ n ∧ p ∉ core ∧
      (p = 117127 ∨ p = 131071 ∨ p = 228223) ∧
      ∀ q, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ core → p ≤ q := by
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
  have h30271P := hmem (by norm_num : Nat.Prime 30271) (by decide) (by decide) h30271
  have hLargeCore : core ⊆ P := Finset.insert_subset h30271P hC
  have hLo (q : ℕ) (hq : q ∈ P) (hout : q ∉ extendedCore) : 93875 ≤ q := by
    have hc : q ∉ OMA.Erdos1052Z11Without240283.core := by
      intro hm
      exact hout (Finset.mem_insert_of_mem hm)
    have hne : q ≠ 30271 := by
      rintro rfl
      exact hout (by decide)
    exact other_ge_93875 hP E hC h30271P hq hc hne
  obtain ⟨p, hp, hOut, hBound⟩ :=
    second_additional_le_228223_of_balance hP E hm4 he4 hNo13 hLargeCore
  obtain ⟨q, hq, hqout, hcases, _, hmin⟩ :=
    exists_least_additional_cases hP E hm4 he4 hC h30271P
      (fun hp => h240283 (hpd hp)) hLo ⟨p, hp, hOut, hBound.trans_lt (by decide)⟩
  have hqbound := (hmin p hp hOut).trans hBound
  have h3 : q = 117127 ∨ q = 131071 ∨ q = 228223 := by
    rcases candidate_below_524288 hcases (hqbound.trans_lt (by decide)) with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact ((by decide : ¬ 493567 ≤ 228223) hqbound).elim
    · exact ((by decide : ¬ 524287 ≤ 228223) hqbound).elim
  have hNo11 : q ≠ 11 := by simpa using (Finset.mem_filter.mp hq).2
  exact ⟨q, (hP q hq).1, (hP q hq).2, hNo11, hpd hq, hqout, h3,
    fun r hr hr2 hr11 hrd hrOut => hmin r (hmem hr hr2 hr11 hrd) hrOut⟩

end OMA.Erdos1052Z11LeastExtraAfter30271
