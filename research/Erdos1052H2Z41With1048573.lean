import Erdos1052H2Z41SupplierGaps

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The large branch with 1048573 supplies 131071 through 4194271. -/
theorem divisor_4194271_with_1048573_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) (hd1048573 : 1048573 ∣ n) : 4194271 ∣ n := by
  have hd524287 := requires_524287_of_166783_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783
  have hd3301 := OMA.Erdos1052Z41TwoAlternatives.divisor_3301_of_3361_of_large_h2 h hS he h4 ha hn2131 hd3361
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hd103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
  have hd131071 := divisor_131071_of_166783_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783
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
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127
  have h163 := mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163
  have hn103 : 103 ∉ P := fun hp => hd103 (dvd_of_mem 103 hp)
  have hn2131' : 2131 ∉ P := fun hp => hn2131 (dvd_of_mem 2131 hp)
  have h3361 := mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd3361
  have h3301 := mem_of_dvd 3301 (by norm_num) (by decide) (by decide) hd3301
  have h26407 := mem_of_dvd 26407 (by norm_num) (by decide) (by decide) hd26407
  have h166783 := mem_of_dvd 166783 (by norm_num) (by decide) (by decide) hd166783
  have h131071 := mem_of_dvd 131071 (by norm_num) (by decide) (by decide) hd131071
  have h524287 := mem_of_dvd 524287 (by norm_num) (by decide) (by decide) hd524287
  have h1048573 := mem_of_dvd 1048573 (by norm_num) (by decide) (by decide) hd1048573
  apply dvd_of_mem
  exact requires_4194271_with_1048573 hP hzP E h4 (Nat.succ_le_of_lt ha) he32
    h127 h163 hn103 hn2131' h3361 h3301 h26407 h166783 h131071 h524287 h1048573
    (fun hCore _ hp hd => deep_supplier_gap_26407 hP E h4 hCore hp hd)
    (fun hCore _ hp hd => deep_supplier_bound_166783 hP E h4 hCore hp hd)
    (fun p hp hd => deep_supplier_bound_13520383 (hP p hp).1 (hP p hp).2 hd)

/-- The two suppliers further bound every simple prime outside the expanded core. -/
theorem additional_prime_bound_with_1048573_and_4194271 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith131071 ⊆ P) (h524287 : 524287 ∈ P)
    (h1048573 : 1048573 ∈ P) (h4194271 : 4194271 ∈ P) :
    ∀ p ∈ P, p ∉ insert 4194271 (insert 1048573 (insert 524287 coreWith131071)) → 1762538 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1762537 : ℚ)) *
      ∏ q ∈ insert 4194271 (insert 1048573 (insert 524287 coreWith131071)),
        (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  have hsubset := Finset.insert_subset h4194271 (Finset.insert_subset h1048573
    (Finset.insert_subset h524287 hCore))
  exact fun p hp hnew => Nat.succ_le_of_lt
    (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hsubset hcap p hp hnew)

end OMA.Erdos1052Z41With26407
