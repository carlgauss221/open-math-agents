import Erdos1052H2Z41Source524287With1048447

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

open private core_with_131071_subset from Erdos1052H2Z41With26407Cap

set_option maxHeartbeats 1500000 in
/-- In the large z = 41 branch without 671743, the unique simple prime supplying
524287 is one of three explicit values or at least 88046661631. -/
theorem source_dividing_n_of_524287_without_671743_of_large_h2 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n)
    (hd26407 : 26407 ∣ n) (hd166783 : 166783 ∣ n) (hn671743 : ¬ 671743 ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ 524287 ∣ p + 1 ∧ n.factorization p = 1 ∧
      (p = 16777183 ∨ p = 85983067 ∨ p = 22011665407 ∨ 88046661631 ≤ p) := by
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
  obtain ⟨p, ⟨hp, hdp, hc⟩, hu⟩ := source_of_524287_with_1048447
    (m := padicValNat 2 n) (e := n.factorization 41) (P := P) hP E h4
    ((by decide : 2 ∣ 32).trans hedvd) hCore
    (mem_of_dvd 524287 (by norm_num) (by decide) (by decide) hd524287)
    (mem_of_dvd 1048447 (by norm_num) (by decide) (by decide) hd1048447)
  have hp41 : p ≠ 41 := fun eq => (by decide : ¬ 524287 ∣ 41 + 1) (eq ▸ hdp)
  have hpPrime := (hP p hp).1
  have hpdvd := dvd_of_mem p hp
  have hpSimple := hs p (Nat.mem_primeFactors.mpr ⟨hpPrime, hpdvd, h.2.ne'⟩) (hP p hp).2 hp41
  refine ⟨p, ⟨hpPrime, hpdvd, hdp, hpSimple, hc⟩, ?_⟩
  intro q hq
  have hq2 : q ≠ 2 := fun eq => (by decide : ¬ 524287 ∣ 2 + 1) (eq ▸ hq.2.2.1)
  have hq41 : q ≠ 41 := fun eq => (by decide : ¬ 524287 ∣ 41 + 1) (eq ▸ hq.2.2.1)
  exact hu q ⟨mem_of_dvd q hq.1 hq2 hq41 hq.2.1, hq.2.2.1, hq.2.2.2.2⟩

end OMA.Erdos1052Z41With26407
