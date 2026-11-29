import Erdos1052H2Z53Without107773FurtherSuppliers

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- In the large 6781 branch without 107773, the balance forces 433981. -/
theorem mem_433981_of_no_107773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) : 433981 ∈ P := by
  have he4 : 4 ≤ e := by omega
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm he4
    h127 h421 h3391 h6781 h53887
  have h216991 := mem_216991_of_no_107773 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773
  exact mem_433981_of_53887_supplier_bounds hP hzP E hm4 hm he h127 h421 h3391 h6781
    h53887 (by omega)
    (fun _ hp hd =>
      Source53887.supplier_13_cutoff_with_53887 hP hzP E hm4 hm he4 h127 h421 h3391 h6781 h53887 hp hd)
    (fun _ hp hd =>
      Source53887.supplier_53887_far_of_no_107773 hP hzP E hm4 hm he4
        h127 h421 h3391 h6781 h53887 hn107773 hp hd)
    (fun _ hp hd => supplier_131071_cutoff_of_mem_6781 hP hzP E hm4 hm he4
      h127 h421 h3391 h6781 hp hd)
    (fun p hp hd => supplier_4194271_lower (hP p hp).1 (hP p hp).2 hd)
    h216991 (fun _ hp hd => supplier_216991_cutoff_of_mem_6781 hP hzP E hm4 hm he4 hp hd)
    (fun _ hp hd => supplier_127_far_of_mem_53887 hP hzP E hm4 hm he4
      h127 h421 h3391 h6781 h53887 hp hd)
    (fun p hp hd => supplier_430783_arithmetic_lower (hP p hp).1 (hP p hp).2 hd)
    (fun _ hp hd => supplier_524287_cutoff hP E hm4 hp hd)
    (fun _ hp hd => supplier_1048573_lower_of_balance hP E hm4 hp hd)
    (fun _ hp hd => supplier_1438207_lower_of_mem_6781 hP hzP E hm4 hm (by omega) hp hd)

/-- In the large 3391 and 6781 branch with 107773 absent, 433981 divides n. -/
theorem large_h2_divisor_433981_of_no_107773 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) : 433981 ∣ n := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩⟩,
      Finset.notMem_singleton.mpr hp53⟩
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 := by omega
  have ha22 : 22 ≤ padicValNat 2 n := by omega
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h53887 := mem_of_dvd 53887 (by norm_num) (by decide) (by decide)
    (large_h2_divisor_53887_of_mem_6781 h hS he h4 ha hd3391 hd6781)
  exact dvd_of_mem 433981
    (mem_433981_of_no_107773 hP hzP E h4 ha22 he32 h127 h421 h3391 h6781 h53887
      (fun hp => hn107773 (dvd_of_mem 107773 hp)))

/-- The established divisors in the 6781 branch without 107773, including 433981. -/
def coreWithout107773With433981 : Finset ℕ := insert 433981 coreWithout107773With524287

/-- Any simple prime outside this enlarged forced set is at least 106832. -/
theorem additional_prime_bound_with_433981 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) :
    ∀ p ∈ P, p ∉ coreWithout107773With433981 → 106832 ≤ p := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h211 := F1 211 (by norm_num) (by decide) (by decide) 421 h421 (by decide)
  have h13567 := mem_13567_of_mem_6781 hP hzP E hm4 hm (by omega) h127 h421 h3391 h6781
  have h131071 := mem_131071_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have hcore : core6781 ⊆ P := by
    intro p hp
    simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hS : coreWith53887And131071 ⊆ P :=
    Finset.insert_subset h131071 (Finset.insert_subset h53887 hcore)
  have h216991 := mem_216991_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have h524287 := mem_524287_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have h433981 := mem_433981_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have hU : coreWithout107773With433981 ⊆ P :=
    Finset.insert_subset h433981 (Finset.insert_subset h524287 (Finset.insert_subset h216991 hS))
  have hcut : (2 : ℚ) ≤ (1 + 1 / (106831 : ℚ)) *
      ∏ p ∈ coreWithout107773With433981, (1 + 1 / (p : ℚ)) := by
    norm_num [coreWithout107773With433981, coreWithout107773With524287, coreWithout107773With216991,
      coreWith53887And131071, core6781, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hU hcut p hp hn)

end OMA.Erdos1052Z53With421.Branch6781
