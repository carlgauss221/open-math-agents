import Erdos1052H2Z41Exclude448141918207
import Erdos1052PrimeIndexCertificates

namespace OMA.Erdos1052Z41With26407

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

open private core_with_131071_subset from Erdos1052H2Z41With26407Cap
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 4096 in
private theorem prime_4126537 : (4126537 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 23) (by decide)
    [2, 2, 2, 3, 3, 37, 1549] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
private theorem prime_74690319701 : (74690319701 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide)
    [2, 2, 5, 5, 181, 4126537] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_4126537 | norm_num

set_option maxRecDepth 4096 in
private theorem prime_448141918207 : (448141918207 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 40) (by decide)
    [2, 3, 74690319701] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_74690319701 | norm_num

set_option maxRecDepth 4096 in
private theorem prime_1073733343 : (1073733343 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 31) (by decide)
    [2, 3, 11, 757, 21491] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
private theorem prime_33554167 : (33554167 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide)
    [2, 3, 239, 23399] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
private theorem prime_16777183 : (16777183 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide)
    [2, 3, 223, 12539] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

set_option maxHeartbeats 1800000 in
/-- With 1073733343 and its required small-source chain present in the large
branch without 671743, 448141918207 cannot divide n. -/
theorem not_dvd_448141918207_of_small_sources_of_large_h2 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n)
    (hd26407 : 26407 ∣ n) (hd166783 : 166783 ∣ n) (hn671743 : ¬ 671743 ∣ n)
    (hd16777183 : 16777183 ∣ n) (hd2096893 : 2096893 ∣ n) (hd4194271 : 4194271 ∣ n)
    (hd33554167 : 33554167 ∣ n) (hd1073733343 : 1073733343 ∣ n) : ¬ 448141918207 ∣ n := by
  intro hd448141918207
  obtain ⟨hd524287, hd1048447⟩ :=
    divisor_1048447_without_671743_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783 hn671743
  have hd3301 :=
    OMA.Erdos1052Z41TwoAlternatives.divisor_3301_of_3361_of_large_h2 h hS he h4 ha hn2131 hd3361
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hn103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
  have hd131071 :=
    divisor_131071_of_166783_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  have hzP : 41 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 41)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp41 : p ≠ 41) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun heq => hp41 (Finset.mem_singleton.mp heq)⟩
  have he2 : 2 ≤ n.factorization 41 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
  have hedvd : 32 ∣ n.factorization 41 := Nat.dvd_of_mod_eq_zero he
  have he32 := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) he2) hedvd
  have hCore : coreWith131071 ⊆ P := core_with_131071_subset (m := padicValNat 2 n)
    (e := n.factorization 41) hP hzP E h4 (Nat.succ_le_of_lt ha) he32
    (mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127)
    (mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163)
    (fun hp => hn103 (dvd_of_mem 103 hp)) (fun hp => hn2131 (dvd_of_mem 2131 hp))
    (mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd3361)
    (mem_of_dvd 3301 (by norm_num) (by decide) (by decide) hd3301)
    (mem_of_dvd 26407 (by norm_num) (by decide) (by decide) hd26407)
    (mem_of_dvd 166783 (by norm_num) (by decide) (by decide) hd166783)
    (mem_of_dvd 131071 (by norm_num) (by decide) (by decide) hd131071)
  have hCore335 : coreWith33554167 ⊆ P := coreWith33554167_subset hCore
    (mem_of_dvd 524287 (by norm_num) (by decide) (by decide) hd524287)
    (mem_of_dvd 1048447 (by norm_num) (by decide) (by decide) hd1048447)
    (mem_of_dvd 16777183 prime_16777183 (by decide) (by decide) hd16777183)
    (mem_of_dvd 2096893 (by norm_num) (by decide) (by decide) hd2096893)
    (mem_of_dvd 4194271 (by norm_num) (by decide) (by decide) hd4194271)
    (mem_of_dvd 33554167 prime_33554167 (by decide) (by decide) hd33554167)
  have hCore107 : coreWith1073733343 ⊆ P := Finset.insert_subset
    (mem_of_dvd 1073733343 prime_1073733343 (by decide) (by decide) hd1073733343) hCore335
  exact not_mem_448141918207_of_1073733343_core
    (m := padicValNat 2 n) (e := n.factorization 41) (P := P) hP E h4 he32 hCore107
    (mem_of_dvd 448141918207 prime_448141918207 (by decide) (by decide) hd448141918207)

end OMA.Erdos1052Z41With26407
