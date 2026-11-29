import Erdos1052H2Z53Source53887Far
import Erdos1052H2Z53Source13With53887
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- In the large branch with 53887 but without its small supplier 107773,
the balance forces 131071. -/
theorem mem_131071_of_no_107773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) : 131071 ∈ P := by
  have he4 : 4 ≤ e := by omega
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm he4
    h127 h421 h3391 h6781 h53887
  exact mem_131071_of_53887_supplier_bounds hP hzP E hm4 hm he h127 h421 h3391 h6781
    h53887 (by omega)
    (fun _ hp hd =>
      Source53887.supplier_13_cutoff_with_53887 hP hzP E hm4 hm he4 h127 h421 h3391 h6781 h53887 hp hd)
    (fun _ hp hd =>
      Source53887.supplier_53887_far_of_no_107773 hP hzP E hm4 hm he4
        h127 h421 h3391 h6781 h53887 hn107773 hp hd)

/-- A large solution in the 3391 and 6781 branch with 107773 absent requires 131071. -/
theorem large_h2_divisor_131071_of_no_107773 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) : 131071 ∣ n := by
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
  exact dvd_of_mem 131071
    (mem_131071_of_no_107773 hP hzP E h4 ha22 he32 h127 h421 h3391 h6781 h53887
      (fun hp => hn107773 (dvd_of_mem 107773 hp)))


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The forced simple primes after adjoining 131071 in the 53887 branch. -/
def coreWith53887And131071 : Finset ℕ := insert 131071 (insert 53887 core6781)

private theorem coreWith53887And131071_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) :
    coreWith53887And131071 ⊆ P := by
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
  have h131071 := mem_131071_of_no_107773 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773
  have hcore : core6781 ⊆ P := by
    intro p hp
    simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hS : coreWith53887And131071 ⊆ P :=
    Finset.insert_subset h131071 (Finset.insert_subset h53887 hcore)
  exact hS

/-- Any simple prime outside the enlarged core is at least 55004. -/
theorem additional_prime_bound_of_no_107773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) :
    ∀ p ∈ P, p ∉ coreWith53887And131071 → 55004 ≤ p := by
  have hz : Nat.Prime 53 := by norm_num
  have hS := coreWith53887And131071_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have hcut : (2 : ℚ) ≤ (1 + 1 / (55003 : ℚ)) *
      ∏ p ∈ coreWith53887And131071, (1 + 1 / (p : ℚ)) := by
    norm_num [coreWith53887And131071, core6781, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hcut p hp hn)

/-- A simple prime supplying 131071 is 4194271 or at least 13631383. -/
theorem supplier_131071_cutoff_of_mem_6781 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (hp : p ∈ P) (hd : 131071 ∣ p + 1) : p = 4194271 ∨ 13631383 ≤ p := by
  by_cases hfar : 13631383 ≤ p
  · exact Or.inr hfar
  left
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 104 := by clear * - hk hfar; omega
  have hkpos : 0 < k := by clear * - hk; omega
  have hodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have htwo : 2 ∣ p + 1 := by
    have ho := Nat.odd_iff.mp hodd
    clear * - ho
    omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ k → q = 13 := by
    intro q hq hq2 hqk
    have h2q := (hq.odd_of_ne_two hq2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hqk
    have hqle := Nat.le_of_dvd hkpos h2q
    have hq53 : q ≠ 53 := by clear * - hqle hlim; omega
    have hqd : q ∣ p + 1 := hk.symm ▸ hqk.mul_left 131071
    have hqP := F1 q hq hq2 (Finset.notMem_singleton.mpr hq53) p hp hqd
    have hqCore : q ∈ core6781 := by
      by_contra hout
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781
        q hqP hout
      clear * - hcut hqle hlim
      omega
    have hqEq : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hqCore
      clear * - hqCore hqle hlim
      omega
    have hdp : 131071 ∣ p + 1 := ⟨k, hk⟩
    rcases hqEq with rfl | rfl | rfl | rfl
    · exact ((by decide : ¬ 131071 ∣ 5 + 1) ((h3src p hp hqd) ▸ hdp)).elim
    · exact (h5no p hp hqd).elim
    · have hEq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hqd (by decide)
      exact ((by decide : ¬ 131071 ∣ 13 + 1) (hEq ▸ hdp)).elim
    · rfl
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi : i ≤ 6 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    exact (Nat.not_le.mpr hlim) ((by decide : 104 ≤ 2 ^ 7).trans
      (hform ▸ hpow.trans (Nat.le_mul_of_pos_right _ (by positivity))))
  have hj : j ≤ 1 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (13 : ℕ)) hj
    have hbig := hpow.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ i))
    exact (Nat.not_le.mpr hlim) ((by decide : 104 ≤ 13 ^ 2).trans (hform ▸ hbig))
  have hpEq : p = 131071 * (2 ^ i * 13 ^ j) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPrime := (hP p hp).1
  rw [hform] at hlim hkEven
  rw [hpEq] at hpPrime ⊢
  clear * - hi hj hlim hkEven hpPrime
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  all_goals norm_num at hkEven
  all_goals norm_num at hpPrime
  all_goals decide


private theorem no_divisor_from_odd_period {q a k t : ℕ}
    (hq : 2 < q) (ht : Odd t) (hperiod : a ^ t ≡ 1 [MOD q]) :
    ¬ q ∣ a ^ k + 1 := by
  intro hd
  have hpow := hd.trans (Odd.nat_add_dvd_pow_add_pow (a ^ k) 1 ht)
  rw [one_pow, ← pow_mul, Nat.mul_comm k t, pow_mul] at hpow
  have hmod := ((hperiod.pow k).add_right 1).symm.trans hpow.modEq_zero_nat
  rw [one_pow] at hmod
  exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide)
    (Nat.modEq_zero_iff_dvd.mp hmod))

/-- In the 6781 branch, 131071 has a unique simple source for even e. -/
theorem simple_supplier_of_131071_of_mem_6781 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e) (heven : e % 2 = 0)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h131071 : 131071 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 131071 ∣ p + 1 ∧ (p = 4194271 ∨ 13631383 ≤ p) := by
  have htwo := no_divisor_from_odd_period (q := 131071) (a := 2) (k := m) (t := 17)
    (by decide) (by decide) (by decide)
  have hother := no_divisor_from_odd_period (q := 131071) (a := 53 ^ 2)
    (k := e / 2) (t := 4369) (by decide) (by decide) (by decide +kernel)
  have heq : 2 * (e / 2) = e := by omega
  rw [← pow_mul, heq] at hother
  have hq : Nat.Prime 131071 := by norm_num
  have hd := (Finset.dvd_prod_of_mem (fun p : ℕ => p) h131071).mul_left (2 ^ (m + 1) * 53 ^ e)
  rw [← E] at hd
  obtain hgeom | hprod := hq.dvd_mul.mp hd
  · obtain h | h := hq.dvd_mul.mp hgeom
    · exact (htwo h).elim
    · exact (hother (by simpa only [Nat.add_comm] using h)).elim
  · obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hprod
    have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
      fun c hc hd => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    refine ⟨p, ⟨hp, hdp, supplier_131071_cutoff_of_mem_6781 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 hp hdp⟩, ?_⟩
    exact fun r hr => F3 131071 hq (by decide) (by decide) r hr.1 p hp hr.2.1 hdp

/-- A prime supplying the small source of 131071 is at least 33554167. -/
theorem supplier_4194271_lower {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 4194271 ∣ p + 1) : 33554167 ≤ p := by
  by_contra! hfar
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hklim : k < 8 := by clear * - hk hfar; omega
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hpEq : p = 4194271 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  rw [hpEq] at hp
  clear * - hp hkpos hklim hkEven
  interval_cases k
  all_goals norm_num at hkEven
  all_goals norm_num at hp

/-- A simple prime supplying 6781 is 216991 or at least 1722373. -/
theorem supplier_6781_next_of_mem_3391 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (hp : p ∈ P) (hd : 6781 ∣ p + 1) : p = 216991 ∨ 1722373 ≤ p := by
  by_cases hfar : 1722373 ≤ p
  · exact Or.inr hfar
  left
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 254 := by clear * - hk hfar; omega
  have hkpos : 0 < k := by clear * - hk; omega
  have hodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have htwo : 2 ∣ p + 1 := by
    have ho := Nat.odd_iff.mp hodd
    clear * - ho
    omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  by_cases hd53 : 53 ∣ k
  · obtain ⟨a, ha⟩ := hd53
    have haeven : 2 ∣ a := (Nat.prime_two.dvd_mul.mp (ha ▸ hkEven)).resolve_left (by decide)
    have ha0 : 0 < a := by clear * - ha hkpos; omega
    have halim : a < 5 := by clear * - ha hlim; omega
    have hpEq : p = 6781 * (53 * a) - 1 := by
      rw [← ha, ← hk, Nat.add_sub_cancel]
    have hpPr := hpEq ▸ (hP p hp).1
    clear * - ha0 halim haeven hpPr
    interval_cases a
    all_goals norm_num at haeven
    all_goals norm_num at hpPr
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ k → q = 13 := by
    intro q hq hq2 hqk
    have hq53 : q ≠ 53 := fun h => hd53 (h ▸ hqk)
    have h2q := (hq.odd_of_ne_two hq2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hqk
    have hqle := Nat.le_of_dvd hkpos h2q
    have hqd : q ∣ p + 1 := hk.symm ▸ hqk.mul_left 6781
    have hqP := F1 q hq hq2 (Finset.notMem_singleton.mpr hq53) p hp hqd
    have hqCore : q ∈ core6781 := by
      by_contra hout
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781
        q hqP hout
      clear * - hcut hqle hlim
      omega
    have hqEq : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hqCore
      clear * - hqCore hqle hlim
      omega
    have hdp : 6781 ∣ p + 1 := ⟨k, hk⟩
    rcases hqEq with rfl | rfl | rfl | rfl
    · exact ((by decide : ¬ 6781 ∣ 5 + 1) ((h3src p hp hqd) ▸ hdp)).elim
    · exact (h5no p hp hqd).elim
    · have hEq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hqd (by decide)
      exact ((by decide : ¬ 6781 ∣ 13 + 1) (hEq ▸ hdp)).elim
    · rfl
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi : i ≤ 7 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    exact (Nat.not_le.mpr hlim) ((by decide : 254 ≤ 2 ^ 8).trans
      (hform ▸ hpow.trans (Nat.le_mul_of_pos_right _ (by positivity))))
  have hj : j ≤ 2 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (13 : ℕ)) hj
    have hbig := hpow.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ i))
    exact (Nat.not_le.mpr hlim) ((by decide : 254 ≤ 13 ^ 3).trans (hform ▸ hbig))
  have hpEq : p = 6781 * (2 ^ i * 13 ^ j) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPrime := (hP p hp).1
  rw [hform] at hlim hkEven
  rw [hpEq] at hpPrime ⊢
  clear * - hi hj hlim hkEven hpPrime
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  all_goals norm_num at hkEven
  all_goals norm_num at hpPrime
  all_goals decide



theorem mem_216991_of_no_107773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) : 216991 ∈ P := by
  have he4 : 4 ≤ e := by omega
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm he4
    h127 h421 h3391 h6781 h53887
  exact mem_216991_of_53887_supplier_bounds hP hzP E hm4 hm he h127 h421 h3391 h6781
    h53887 (by omega)
    (fun _ hp hd =>
      Source53887.supplier_13_cutoff_with_53887 hP hzP E hm4 hm he4 h127 h421 h3391 h6781 h53887 hp hd)
    (fun _ hp hd =>
      Source53887.supplier_53887_far_of_no_107773 hP hzP E hm4 hm he4
        h127 h421 h3391 h6781 h53887 hn107773 hp hd)
    (fun _ hp hd => supplier_131071_cutoff_of_mem_6781 hP hzP E hm4 hm he4
      h127 h421 h3391 h6781 hp hd)
    (fun p hp hd => supplier_4194271_lower (hP p hp).1 (hP p hp).2 hd)
    (fun _ hp hd => supplier_6781_next_of_mem_3391 hP hzP E hm4 hm he4
      h127 h421 h3391 h6781 hp hd)

/-- A large solution in the 3391 and 6781 branch with 107773 absent requires 216991. -/
theorem large_h2_divisor_216991_of_no_107773 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) : 216991 ∣ n := by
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
  exact dvd_of_mem 216991
    (mem_216991_of_no_107773 hP hzP E h4 ha22 he32 h127 h421 h3391 h6781 h53887
      (fun hp => hn107773 (dvd_of_mem 107773 hp)))

/-- The enlarged forced set in the branch with 107773 absent. -/
def coreWithout107773With216991 : Finset ℕ := insert 216991 coreWith53887And131071

/-- Every simple prime outside the enlarged forced set is at least 73680. -/
theorem additional_prime_bound_with_216991 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) :
    ∀ p ∈ P, p ∉ coreWithout107773With216991 → 73680 ≤ p := by
  have hz : Nat.Prime 53 := by norm_num
  have hS := coreWith53887And131071_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have h216991 := mem_216991_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have hU : coreWithout107773With216991 ⊆ P := Finset.insert_subset h216991 hS
  have hcut : (2 : ℚ) ≤ (1 + 1 / (73679 : ℚ)) *
      ∏ p ∈ coreWithout107773With216991, (1 + 1 / (p : ℚ)) := by
    norm_num [coreWithout107773With216991, coreWith53887And131071, core6781,
      Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hU hcut p hp hn)

private theorem not_dvd_even_power_add_one_216991 {a k : ℕ} (hk : k % 2 = 0) :
    ¬ 216991 ∣ a ^ k + 1 := by
  intro hd
  let hPrime : Fact (Nat.Prime 216991) := ⟨by norm_num⟩
  have hmod := (ZMod.natCast_eq_zero_iff (a ^ k + 1) 216991).mpr hd
  push_cast at hmod
  have hneg : (a : ZMod 216991) ^ k = -1 := eq_neg_of_add_eq_zero_left hmod
  let u : ZMod 216991 := (a : ZMod 216991) ^ (k / 2)
  have hsq : u ^ 2 = -1 := by
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm, show 2 * (k / 2) = k by omega]
    exact hneg
  have hn : u ≠ 0 := by
    intro hu
    simp [hu] at hsq
  have hfull : u ^ 216990 = 1 := ZMod.pow_card_sub_one_eq_one hn
  have hhalf : (u ^ 2) ^ 108495 = 1 := by rw [← pow_mul]; exact hfull
  rw [hsq, (show Odd (108495 : ℕ) by decide).neg_one_pow] at hhalf
  exact (by decide : (-1 : ZMod 216991) ≠ 1) hhalf

/-- The simple prime 216991 has a unique simple supplier with both exponents even. -/
theorem simple_supplier_of_216991 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he2 : e % 2 = 0) (h216991 : 216991 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 216991 ∣ p + 1 :=
  Source53887.supply_of_balance hP E h216991 (by decide)
    (not_dvd_even_power_add_one_216991 (by omega)) (not_dvd_even_power_add_one_216991 he2)

set_option maxHeartbeats 1200000 in
/-- Every simple supplier of 216991 equals 433981 or is at least 6943711. -/
theorem supplier_216991_cutoff_of_mem_6781 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (hp : p ∈ P) (hd : 216991 ∣ p + 1) : p = 433981 ∨ 6943711 ≤ p := by
  by_cases hfar : 6943711 ≤ p
  · exact Or.inr hfar
  left
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hklim : k < 32 := by clear * - hk hfar; omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hpEq : p = 216991 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  have hpr : (216991 * k - 1).Prime := by rw [← hpEq]; exact (hP p hp).1
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have hn7 : ¬ 7 ∣ p + 1 := by
    intro h7
    have h := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 h7 (by decide)
    have hbig : 216990 ≤ p := by clear * - hk hkpos; omega
    clear * - h hbig
    omega
  have hkmod : k % 2 = 0 := Nat.mod_eq_zero_of_dvd hkEven
  have hcases : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨
      k = 16 ∨ k = 18 ∨ k = 20 ∨ k = 22 ∨ k = 24 ∨ k = 26 ∨ k = 28 ∨ k = 30 := by
    clear * - hkpos hklim hkmod
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpEq
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ (216991 * 4 - 1 : ℕ))
        (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ (216991 * 6 - 1 : ℕ))
        (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 137 ∣ (216991 * 8 - 1 : ℕ))
        (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ (216991 * 10 - 1 : ℕ))
        (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 293 ∣ (216991 * 12 - 1 : ℕ))
        (by decide) (by decide)) hpr).elim
  · exact (hn7 (by
      rw [hpEq]
      decide)).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ (216991 * 16 - 1 : ℕ))
        (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ (216991 * 18 - 1 : ℕ))
        (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ (216991 * 20 - 1 : ℕ))
        (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ (216991 * 22 - 1 : ℕ))
        (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ (216991 * 24 - 1 : ℕ))
        (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ (216991 * 26 - 1 : ℕ))
        (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ (216991 * 28 - 1 : ℕ))
        (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 487 ∣ (216991 * 30 - 1 : ℕ))
        (by decide) (by decide)) hpr).elim

private theorem source_127_through_650000 {i j a : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 12)
    (hj : j ≤ 2) (ha : a ≤ 3) (hlim : 2 ^ i * 53 ^ j * 13 ^ a < 5120)
    (hplo : 430783 ≤ 127 * (2 ^ i * 53 ^ j * 13 ^ a) - 1)
    (hp : (127 * (2 ^ i * 53 ^ j * 13 ^ a) - 1).Prime) :
    127 * (2 ^ i * 53 ^ j * 13 ^ a) - 1 = 430783 := by
  interval_cases i <;> interval_cases j <;> interval_cases a
  all_goals norm_num at hlim
  all_goals norm_num at hplo
  all_goals norm_num at hp
  all_goals decide

/-- With 53887 present a simple supplier of 127 equals 430783 or is at least 650000. -/
theorem supplier_127_cutoff_of_mem_53887 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hp : p ∈ P) (hd : 127 ∣ p + 1) : p = 430783 ∨ 650000 ≤ p := by
  by_cases hfar : 650000 ≤ p
  · exact Or.inr hfar
  left
  have he3 : 3 ≤ e := by omega
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he3 h127 h421 h h3391
  have hplo := (supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127 h421 hp hd).resolve_left
    (fun eq => hn3301 (eq ▸ hp))
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 5120 := by clear * - hk hfar; omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  let T : Finset ℕ := {2, 53, 13}
  have hsub : k.primeFactors ⊆ T := by
    intro r hr
    by_contra hnT
    obtain ⟨hrPr, hrk, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := fun heq => hnT (by simp [T, heq])
    have hr53 : r ≠ 53 := fun heq => hnT (by simp [T, heq])
    have hr13 : r ≠ 13 := fun heq => hnT (by simp [T, heq])
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 127
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ core6781 := by
      by_contra hnCore
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 r hrP hnCore
      clear * - hcut hlim hrSmall
      omega
    have hrCase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 127 ∨ r = 211 ∨ r = 421 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hrCore
      clear * - hrCore hr13 hrSmall hlim
      omega
    rcases hrCase with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ¬ 127 ∣ 5 + 1) ((h3src p hp hrd) ▸ (show 127 ∣ p + 1 from ⟨k, hk⟩))
    · exact h5no p hp hrd
    · have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
      exact (by decide : ¬ 127 ∣ 13 + 1) (heq ▸ (show 127 ∣ p + 1 from ⟨k, hk⟩))
    · exact F6 127 (by norm_num) (by decide) (by decide) p hp
        (hk.symm ▸ Nat.mul_dvd_mul_left 127 hrk)
    · have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hrd (by decide)
      exact (by decide : ¬ 127 ∣ 421 + 1) (heq ▸ (show 127 ∣ p + 1 from ⟨k, hk⟩))
    · have heq := F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887 hrd (by decide)
      exact (by decide : ¬ 127 ∣ 53887 + 1) (heq ▸ (show 127 ∣ p + 1 from ⟨k, hk⟩))
  have hi1 : 1 ≤ k.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hkpos)).mp hkEven
  have exponent_le {q b : ℕ} (hq : q.Prime) (hb : 5120 ≤ q ^ (b + 1)) :
      k.factorization q ≤ b := by
    by_contra! hbad
    have hpow := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show b + 1 ≤ k.factorization q by omega)
    exact (Nat.not_le.mpr hlim) (hb.trans (Nat.le_of_dvd hkpos hpow))
  have hi := exponent_le (q := 2) (b := 12) Nat.prime_two (by decide)
  have hj := exponent_le (q := 53) (b := 2) hz (by decide)
  have ha := exponent_le (q := 13) (b := 3) (by norm_num) (by decide)
  have hform : k = 2 ^ k.factorization 2 * 53 ^ k.factorization 53 * 13 ^ k.factorization 13 := by
    calc
      k = ∏ q ∈ k.primeFactors, q ^ k.factorization q :=
        Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hkpos)
      _ = ∏ q ∈ T, q ^ k.factorization q := by
        apply Finset.prod_subset hsub
        intro q _ hq
        have hq0 : k.factorization q = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa only [Nat.support_factorization] using hq
        simp [hq0]
      _ = _ := by norm_num [T, Finset.prod_insert, Finset.prod_singleton, mul_assoc]
  have hpEq : p = 127 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 * 13 ^ k.factorization 13) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPrime := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPrime hplo ⊢
  exact source_127_through_650000 hi1 hi hj ha hlim hplo hpPrime

/-- An odd prime supplying 433981 is at least 3471847. -/
theorem supplier_433981_lower {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 433981 ∣ p + 1) : 3471847 ≤ p := by
  by_contra! hfar
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hklim : k < 8 := by clear * - hk hfar; omega
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hpEq : p = 433981 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  rw [hpEq] at hp
  have hkc : k = 2 ∨ k = 4 ∨ k = 6 := by clear * - hkpos hklim hkEven; omega
  rcases hkc with rfl | rfl | rfl
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 283 ∣ 433981 * 2 - 1) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 433981 * 4 - 1) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 433981 * 6 - 1) (by decide) (by decide) hp

/-- A simple prime supplying 1438207 is at least 37393381. -/
theorem supplier_1438207_lower_of_mem_6781 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (hp : p ∈ P) (hd : 1438207 ∣ p + 1) : 37393381 ≤ p := by
  by_contra! hfar
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hklim : k < 26 := by clear * - hk hfar; omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hpEq : p = 1438207 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  have hpPrime := hpEq ▸ (hP p hp).1
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he
  have hn3 : ¬ 3 ∣ k := by
    intro h
    have heq := h3src p hp (hk.symm ▸ h.mul_left 1438207)
    clear * - heq hk hkpos
    omega
  have hn5 : ¬ 5 ∣ k := fun h => h5no p hp (hk.symm ▸ h.mul_left 1438207)
  have hn7 : ¬ 7 ∣ k := by
    intro h
    have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13
      (hk.symm ▸ h.mul_left 1438207) (by decide)
    clear * - heq hk hkpos
    omega
  have htable : ∀ j : Fin 26, 0 < (j : ℕ) → 2 ∣ (j : ℕ) → ¬ 3 ∣ (j : ℕ) →
      ¬ 5 ∣ (j : ℕ) → ¬ 7 ∣ (j : ℕ) →
      (j : ℕ) = 2 ∨ (j : ℕ) = 4 ∨ (j : ℕ) = 8 ∨ (j : ℕ) = 16 ∨ (j : ℕ) = 22 := by decide
  have hkc := htable ⟨k, hklim⟩ hkpos hkEven hn3 hn5 hn7
  rcases hkc with rfl | rfl | rfl | rfl | rfl
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 709 ∣ 1438207 * 2 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1438207 * 4 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1438207 * 8 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1438207 * 16 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1438207 * 22 - 1) (by decide) (by decide) hpPrime

/-- In the large 6781 branch without 107773, the balance forces 524287. -/
theorem mem_524287_of_no_107773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) : 524287 ∈ P := by
  have he4 : 4 ≤ e := by omega
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm he4
    h127 h421 h3391 h6781 h53887
  have h216991 := mem_216991_of_no_107773 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773
  exact mem_524287_of_53887_supplier_bounds hP hzP E hm4 hm he h127 h421 h3391 h6781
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
    (fun _ hp hd => supplier_127_cutoff_of_mem_53887 hP hzP E hm4 hm he4
      h127 h421 h3391 h6781 h53887 hp hd)
    (fun p hp hd => supplier_433981_lower (hP p hp).1 (hP p hp).2 hd)
    (fun _ hp hd => supplier_1438207_lower_of_mem_6781 hP hzP E hm4 hm (by omega) hp hd)

/-- In the large 3391 and 6781 branch with 107773 absent, 524287 divides n. -/
theorem large_h2_divisor_524287_of_no_107773 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) : 524287 ∣ n := by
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
  exact dvd_of_mem 524287
    (mem_524287_of_no_107773 hP hzP E h4 ha22 he32 h127 h421 h3391 h6781 h53887
      (fun hp => hn107773 (dvd_of_mem 107773 hp)))

/-- The established divisors in the 6781 branch without 107773, including 524287. -/
def coreWithout107773With524287 : Finset ℕ := insert 524287 coreWithout107773With216991

/-- Any simple prime outside the enlarged forced set is at least 85728. -/
theorem additional_prime_bound_with_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) :
    ∀ p ∈ P, p ∉ coreWithout107773With524287 → 85728 ≤ p := by
  have hz : Nat.Prime 53 := by norm_num
  have hS := coreWith53887And131071_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have h216991 := mem_216991_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have h524287 := mem_524287_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have hU : coreWithout107773With524287 ⊆ P :=
    Finset.insert_subset h524287 (Finset.insert_subset h216991 hS)
  have hcut : (2 : ℚ) ≤ (1 + 1 / (85727 : ℚ)) *
      ∏ p ∈ coreWithout107773With524287, (1 + 1 / (p : ℚ)) := by
    norm_num [coreWithout107773With524287, coreWithout107773With216991, coreWith53887And131071,
      core6781, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hU hcut p hp hn)

/-- A simple prime supplying 524287 is 1048573 or at least 16777183. -/
theorem supplier_524287_cutoff {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hp : p ∈ P) (hd : 524287 ∣ p + 1) :
    p = 1048573 ∨ 16777183 ≤ p := by
  by_cases hfar : 16777183 ≤ p
  · exact Or.inr hfar
  left
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hklim : k < 32 := by clear * - hk hfar; omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hpEq : p = 524287 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  have hpPrime := hpEq ▸ (hP p hp).1
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, _, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hkc : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨
      k = 16 ∨ k = 18 ∨ k = 20 ∨ k = 22 ∨ k = 24 ∨ k = 26 ∨ k = 28 ∨ k = 30 := by
    clear * - hkpos hklim hkEven
    omega
  rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpEq
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 524287 * 4 - 1) (by decide) (by decide) hpPrime).elim
  · have heq := h3src p hp (hk.symm ▸ (by decide : 3 ∣ 524287 * 6))
    clear * - heq hpEq
    omega
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 524287 * 8 - 1) (by decide) (by decide) hpPrime).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 524287 * 10 - 1) (by decide) (by decide) hpPrime).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 524287 * 12 - 1) (by decide) (by decide) hpPrime).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 577 ∣ 524287 * 14 - 1) (by decide) (by decide) hpPrime).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 524287 * 16 - 1) (by decide) (by decide) hpPrime).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 524287 * 18 - 1) (by decide) (by decide) hpPrime).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 524287 * 20 - 1) (by decide) (by decide) hpPrime).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 524287 * 22 - 1) (by decide) (by decide) hpPrime).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 47 ∣ 524287 * 24 - 1) (by decide) (by decide) hpPrime).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 557 ∣ 524287 * 26 - 1) (by decide) (by decide) hpPrime).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 524287 * 28 - 1) (by decide) (by decide) hpPrime).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 524287 * 30 - 1) (by decide) (by decide) hpPrime).elim

/-- In the branch without 107773, 524287 has a unique simple source. -/
theorem simple_supplier_of_524287_of_no_107773 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) :
    ∃! p : ℕ, p ∈ P ∧ 524287 ∣ p + 1 ∧ (p = 1048573 ∨ 16777183 ≤ p) := by
  have h524287 := mem_524287_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have htwo := no_divisor_from_odd_period (q := 524287) (a := 2) (k := m) (t := 19)
    (by decide) (by decide) (by decide)
  have hother := no_divisor_from_odd_period (q := 524287) (a := 53) (k := e) (t := 37449)
    (by decide) (by decide) (by decide +kernel)
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ :=
    Source53887.supply_of_balance hP E h524287 (by decide) htwo hother
  exact ⟨p, ⟨hp, hd, supplier_524287_cutoff hP E hm4 hp hd⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch6781
