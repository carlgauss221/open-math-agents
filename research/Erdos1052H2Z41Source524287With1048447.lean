import Erdos1052H2Z41BothRequiredLeaves

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

open private core_with_131071_subset from Erdos1052H2Z41With26407Cap
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources

private theorem source_524287_cofactor_prime {m e p t r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith131071 ⊆ P) (h1048447 : 1048447 ∈ P)
    (hp : p ∈ P) (ht : p + 1 = 2 * 524287 * t) (htpos : 0 < t) (htsmall : t < 83968)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrt : r ∣ t) : r = 41 ∨ r = 3361 ∨ r = 26407 := by
  by_cases hr41 : r = 41
  · exact Or.inl hr41
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdiv))
  have hd : 524287 ∣ p + 1 := ⟨2 * t, by rw [ht]; ring⟩
  have hrd : r ∣ p + 1 := by rw [ht]; exact hrt.mul_left _
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
  have hrlt := (Nat.le_of_dvd htpos hrt).trans_lt htsmall
  have hrCore : r ∈ coreWith131071 := by
    by_contra hn
    have := additional_prime_bound_with_131071 hP E hCore r hrP hn
    omega
  have hc : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 127 ∨ r = 163 ∨ r = 1303 ∨
      r = 3301 ∨ r = 3361 ∨ r = 8191 ∨ r = 26407 := by
    simp only [coreWith131071, Finset.mem_insert, Finset.mem_singleton] at hrCore
    omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((by decide : ¬ 524287 ∣ 5 + 1) (h3src p hp hrd ▸ hd)).elim
  · exact (h5no p hp hrd).elim
  · rw [F3 7 hr hr2 (by decide) p hp 13 (hCore (by decide)) hrd (by decide)] at hd
    norm_num at hd
  · rw [F3 13 hr hr2 (by decide) p hp 3301 (hCore (by decide)) hrd (by decide)] at hd
    norm_num at hd
  · rw [F3 127 hr hr2 (by decide) p hp 3301 (hCore (by decide)) hrd (by decide)] at hd
    norm_num at hd
  · rw [F3 163 hr hr2 (by decide) p hp 1303 (hCore (by decide)) hrd (by decide)] at hd
    norm_num at hd
  · rw [F3 1303 hr hr2 (by decide) p hp 166783 (hCore (by decide)) hrd (by decide)] at hd
    norm_num at hd
  · rw [F3 3301 hr hr2 (by decide) p hp 26407 (hCore (by decide)) hrd (by decide)] at hd
    norm_num at hd
  · exact Or.inr (Or.inl rfl)
  · rw [F3 8191 hr hr2 (by decide) p hp 1048447 h1048447 hrd (by decide)] at hd
    norm_num at hd
  · exact Or.inr (Or.inr rfl)

private theorem cofactor_small_quotient_eq_two_pow {t s k : ℕ}
    (hs : 3361 ≤ s) (htsmall : t < 83968) (ht : t = s * k) (htpos : 0 < t)
    (hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ t → r = 41 ∨ r = 3361 ∨ r = 26407) :
    ∃ i, k = 2 ^ i := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk => by rw [hk, mul_zero] at ht; omega
  have hklt : k < 41 := by
    have hmul := Nat.mul_le_mul_right k hs
    omega
  apply two_pow_of_no_odd_prime
  intro r hr hr2 hrk
  have hrt : r ∣ t := ht ▸ hrk.mul_left s
  have hle := Nat.le_of_dvd hkpos hrk
  rcases hodd r hr hr2 hrt with rfl | rfl | rfl <;> omega

private theorem source_with_factor_3361_impossible {i : ℕ} (hsmall : 3361 * 2 ^ i < 83968)
    (hp : (2 * 524287 * (3361 * 2 ^ i) - 1).Prime) : False := by
  have hi : i < 5 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    omega
  interval_cases i
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 41 ∣ 3524257213) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 7048514427) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 14097028855) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 28194057711) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 113 ∣ 56388115423) (by decide) (by decide)) hp

private theorem source_with_factor_26407_impossible {i : ℕ} (hsmall : 26407 * 2 ^ i < 83968)
    (hp : (2 * 524287 * (26407 * 2 ^ i) - 1).Prime) : False := by
  have hi : i < 2 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    omega
  interval_cases i
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 89 ∣ 27689693617) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 55379387235) (by decide) (by decide)) hp

private theorem smooth_source_524287_cases {i j : ℕ} (hsmall : 2 ^ i * 41 ^ j < 83968)
    (hp : (2 * 524287 * (2 ^ i * 41 ^ j) - 1).Prime) :
    2 * 524287 * (2 ^ i * 41 ^ j) - 1 = 1048573 ∨
    2 * 524287 * (2 ^ i * 41 ^ j) - 1 = 16777183 ∨
    2 * 524287 * (2 ^ i * 41 ^ j) - 1 = 85983067 ∨
    2 * 524287 * (2 ^ i * 41 ^ j) - 1 = 22011665407 := by
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 17) (l := 4) hsmall (by decide) (by decide)
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2097147) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 4194295) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 8388591) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 33554367) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 67108735) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 134217471) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 268434943) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 536869887) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1073739775) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2147479551) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 59 ∣ 4294959103) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 8589918207) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 17179836415) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 34359672831) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 20897 ∣ 68719345663) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 42991533) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 171966135) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 343932271) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 687864543) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 277 ∣ 1375729087) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2751458175) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 79 ∣ 5502916351) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 11005832703) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 44023330815) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 9619 ∣ 1762652893) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 3525305787) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 7050611575) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 14101223151) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 47 ∣ 28202446303) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 56404892607) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 72268768653) (by decide) (by decide) hp).elim

/-- With 1048447 already supplying 8191, the simple source of 524287 has three
possible values below 88046661631. -/
theorem supplier_bound_524287_with_1048447 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith131071 ⊆ P) (h524287 : 524287 ∈ P)
    (h1048447 : 1048447 ∈ P) (hp : p ∈ P) (hd : 524287 ∣ p + 1) :
    p = 16777183 ∨ p = 85983067 ∨ p = 22011665407 ∨ 88046661631 ≤ p := by
  by_cases hlarge : 88046661631 ≤ p
  · exact Or.inr (Or.inr (Or.inr hlarge))
  have hpPrime := (hP p hp).1
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier hpPrime (hP p hp).2 (by decide) hd
  have htsmall : t < 83968 := by clear * - ht hlarge; omega
  have hcofactor (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrt : r ∣ t) :=
    source_524287_cofactor_prime hP E hm4 hCore h1048447 hp ht htpos htsmall hr hr2 hrt
  have hpEq : p = 2 * 524287 * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  by_cases h3361 : 3361 ∣ t
  · obtain ⟨k, hk⟩ := h3361
    obtain ⟨i, rfl⟩ := cofactor_small_quotient_eq_two_pow (by decide) htsmall hk htpos hcofactor
    rw [hk] at hpEq htsmall
    exact (source_with_factor_3361_impossible htsmall (hpEq ▸ hpPrime)).elim
  by_cases h26407 : 26407 ∣ t
  · obtain ⟨k, hk⟩ := h26407
    obtain ⟨i, rfl⟩ := cofactor_small_quotient_eq_two_pow (by decide) htsmall hk htpos hcofactor
    rw [hk] at hpEq htsmall
    exact (source_with_factor_26407_impossible htsmall (hpEq ▸ hpPrime)).elim
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq htpos.ne' (z := 41) (by
    intro r hr hr2 hrt
    rcases hcofactor r hr hr2 hrt with hr41 | rfl | rfl
    · exact hr41
    · exact (h3361 hrt).elim
    · exact (h26407 hrt).elim)
  rw [hform] at hpEq htsmall
  obtain hp0 | hp1 | hp2 | hp3 := smooth_source_524287_cases htsmall (hpEq ▸ hpPrime)
  · exact (small_suppliers_are_incompatible hP E hCore h524287 ((hpEq.trans hp0) ▸ hp) h1048447).elim
  · exact Or.inl (hpEq.trans hp1)
  · exact Or.inr (Or.inl (hpEq.trans hp2))
  · exact Or.inr (Or.inr (Or.inl (hpEq.trans hp3)))

/-- The sharper bound applies to the unique simple source of 524287 when e is even. -/
theorem source_of_524287_with_1048447 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he2 : 2 ∣ e) (hCore : coreWith131071 ⊆ P)
    (h524287 : 524287 ∈ P) (h1048447 : 1048447 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 524287 ∣ p + 1 ∧
      (p = 16777183 ∨ p = 85983067 ∨ p = 22011665407 ∨ 88046661631 ≤ p) := by
  obtain ⟨p, ⟨hp, hd, _⟩, huniq⟩ := source_of_524287 hP E hm4 he2 h524287
  refine ⟨p, ⟨hp, hd, supplier_bound_524287_with_1048447 hP E hm4 hCore h524287 h1048447 hp hd⟩, ?_⟩
  intro q hq
  exact huniq q ⟨hq.1, hq.2.1, supplier_bound_524287 hP E hm4 hq.1 hq.2.1⟩

/-- With both leaves present, any additional simple prime is at least 1241204. -/
theorem additional_prime_bound_with_524287_and_1048447 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith131071 ⊆ P) (h524287 : 524287 ∈ P) (h1048447 : 1048447 ∈ P) :
    ∀ p ∈ P, p ∉ insert 1048447 (insert 524287 coreWith131071) → 1241204 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1241203 : ℚ)) *
      ∏ q ∈ insert 1048447 (insert 524287 coreWith131071), (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  exact fun p hp hout => Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E
    (Finset.insert_subset h1048447 (Finset.insert_subset h524287 hCore)) hcap p hp hout)

/-- Including the three smallest sources for 524287, 1048447 and 131071
raises the cutoff for the other simple primes to 32521970. -/
theorem additional_prime_bound_with_three_small_sources {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith131071 ⊆ P) (h524287 : 524287 ∈ P) (h1048447 : 1048447 ∈ P)
    (h16777183 : 16777183 ∈ P) (h2096893 : 2096893 ∈ P) (h4194271 : 4194271 ∈ P) :
    ∀ p ∈ P, p ∉ insert 16777183 (insert 2096893 (insert 4194271
      (insert 1048447 (insert 524287 coreWith131071)))) → 32521970 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (32521969 : ℚ)) *
      ∏ q ∈ insert 16777183 (insert 2096893 (insert 4194271
        (insert 1048447 (insert 524287 coreWith131071)))), (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  have hsub := Finset.insert_subset h16777183 (Finset.insert_subset h2096893
    (Finset.insert_subset h4194271 (Finset.insert_subset h1048447 (Finset.insert_subset h524287 hCore))))
  exact fun p hp hout => Nat.succ_le_of_lt
    (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hsub hcap p hp hout)

/-- In the three-small-source branch, the simple source of 26407 is at least 69291967. -/
theorem supplier_bound_26407_with_three_small_sources {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith131071 ⊆ P) (h524287 : 524287 ∈ P)
    (h1048447 : 1048447 ∈ P) (h16777183 : 16777183 ∈ P) (h2096893 : 2096893 ∈ P)
    (h4194271 : 4194271 ∈ P) (hp : p ∈ P) (hd : 26407 ∣ p + 1) : 69291967 ≤ p := by
  refine (deep_supplier_gap_26407 hP E hm4 hCore hp hd).resolve_left fun heq => ?_
  have hbound := additional_prime_bound_with_three_small_sources hP E hCore h524287 h1048447
    h16777183 h2096893 h4194271 13520383 (heq ▸ hp) (by decide)
  omega

end OMA.Erdos1052Z41With26407
