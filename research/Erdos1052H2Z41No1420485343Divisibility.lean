import Erdos1052H2Z41ExcludeBothDeepSources
import Erdos1052H2Z41No448141918207Divisibility

namespace OMA.Erdos1052Z41With26407

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

open private core_with_131071_subset from Erdos1052H2Z41With26407Cap
open private prime_33554167 prime_16777183 from Erdos1052H2Z41No448141918207Divisibility

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 4096 in
private theorem prime_5502883387 : (5502883387 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 33) (by decide)
    [2, 3, 7, 11, 13, 37, 24763] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
private theorem prime_1420485343 : (1420485343 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide)
    [2, 3, 163, 1452439] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

set_option maxHeartbeats 1800000 in
/-- For the large z = 41 branch without 671743, the small-source chain through
5502883387 excludes 1420485343 and bounds the simple suppliers of 26407. -/
theorem source_26407_bounds_with_5502883387_of_large_h2 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n)
    (hd26407 : 26407 ∣ n) (hd166783 : 166783 ∣ n) (hn671743 : ¬ 671743 ∣ n)
    (hd16777183 : 16777183 ∣ n) (hd2096893 : 2096893 ∣ n) (hd4194271 : 4194271 ∣ n)
    (hd33554167 : 33554167 ∣ n) (hd5502883387 : 5502883387 ∣ n) :
    (¬ 1420485343 ∣ n) ∧
      ∀ p, p.Prime → p ∣ n → 26407 ∣ p + 1 → 4434685951 ≤ p := by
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
  have h550 := mem_of_dvd 5502883387 prime_5502883387 (by decide) (by decide) hd5502883387
  refine ⟨fun hd => ?_, ?_⟩
  · exact excludes_1420485343_with_5502883387
      (m := padicValNat 2 n) (e := n.factorization 41) (P := P) hP E h4 he32 hCore335 h550
      (mem_of_dvd 1420485343 prime_1420485343 (by decide) (by decide) hd)
  · intro p hpPrime hpdvd hdiv
    have hp2 : p ≠ 2 := fun heq => (by decide : ¬ 26407 ∣ 2 + 1) (heq ▸ hdiv)
    have hp41 : p ≠ 41 := fun heq => (by decide : ¬ 26407 ∣ 41 + 1) (heq ▸ hdiv)
    exact supplier_bound_26407_with_5502883387
      (m := padicValNat 2 n) (e := n.factorization 41) (P := P) hP E h4 he32 hCore335 h550
      (mem_of_dvd p hpPrime hp2 hp41 hpdvd) hdiv

/-- Within the fourth core of the z = 41 frontier reduction, the full
small-source chain through 1420485343 leaves only v₂(n) ≤ 21. -/
theorem valuation_le_21_for_fourth_core_with_small_sources {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (hCore : ∀ p ∈ ({7, 13, 127, 163, 1303, 3301, 3361, 8191} : Finset ℕ), p ∣ n)
    (hn2131 : ¬ 2131 ∣ n) (hn671743 : ¬ 671743 ∣ n)
    (hChain : ∀ p ∈ ({26407, 166783, 16777183, 2096893, 4194271, 33554167, 5502883387,
      1420485343} : Finset ℕ), p ∣ n) : padicValNat 2 n ≤ 21 := by
  by_contra! ha
  exact (source_26407_bounds_with_5502883387_of_large_h2 h hS he h4 ha hn2131
    (hCore 3361 (by decide)) (hChain 26407 (by decide)) (hChain 166783 (by decide)) hn671743
    (hChain 16777183 (by decide)) (hChain 2096893 (by decide)) (hChain 4194271 (by decide))
    (hChain 33554167 (by decide)) (hChain 5502883387 (by decide))).1 (hChain 1420485343 (by decide))

end OMA.Erdos1052Z41With26407
