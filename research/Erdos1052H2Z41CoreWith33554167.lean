import Erdos1052H2Z41Source16777183

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources
open private small_cofactor_prime small_quotient_of_cofactor_eq_two_pow cofactor_eq_two_pow_mul_41_pow
  from Erdos1052H2Z41Source16777183
open private supplier_form_below_3361 from Erdos1052H2Z41SupplierGaps

/-- The forced set with 524287 and 1048447, when the least sources of
524287, 1048447, 131071 and 4194271 are present. -/
def coreWith33554167 : Finset ℕ :=
  insert 33554167 (insert 4194271 (insert 2096893 (insert 16777183
    (insert 1048447 (insert 524287 coreWith131071)))))

theorem coreWith33554167_subset {P : Finset ℕ} (hCore : coreWith131071 ⊆ P)
    (h524287 : 524287 ∈ P) (h1048447 : 1048447 ∈ P) (h16777183 : 16777183 ∈ P)
    (h2096893 : 2096893 ∈ P) (h4194271 : 4194271 ∈ P) (h33554167 : 33554167 ∈ P) :
    coreWith33554167 ⊆ P :=
  Finset.insert_subset h33554167 (Finset.insert_subset h4194271 (Finset.insert_subset h2096893
    (Finset.insert_subset h16777183 (Finset.insert_subset h1048447 (Finset.insert_subset h524287 hCore)))))

private theorem coreWith131071_subset_coreWith33554167 : coreWith131071 ⊆ coreWith33554167 := by
  intro p hp
  simp [coreWith33554167, hp]

/-- When 16777183 supplies 524287, the other simple primes outside the
enlarged set are at least 1340366. -/
theorem additional_prime_bound_with_16777183 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith131071 ⊆ P) (h524287 : 524287 ∈ P) (h1048447 : 1048447 ∈ P)
    (h16777183 : 16777183 ∈ P) :
    ∀ p ∈ P, p ∉ insert 16777183 (insert 1048447 (insert 524287 coreWith131071)) → 1340366 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1340365 : ℚ)) *
      ∏ q ∈ insert 16777183 (insert 1048447 (insert 524287 coreWith131071)), (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  exact fun p hp hout => Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E
    (Finset.insert_subset h16777183 (Finset.insert_subset h1048447 (Finset.insert_subset h524287 hCore)))
    hcap p hp hout)

/-- The presence of 33554167 raises the cutoff in the least-source branch. -/
theorem additional_prime_bound_with_33554167 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith33554167 ⊆ P) :
    ∀ p ∈ P, p ∉ coreWith33554167 → 1057208173 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1057208172 : ℚ)) *
      ∏ q ∈ coreWith33554167, (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith33554167, coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  exact fun p hp hout => Nat.succ_le_of_lt
    (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hCore hcap p hp hout)

private theorem source_26407_with_3361_factor {i : ℕ} (hsmall : 3361 * 2 ^ i < 83968)
    (hp : (2 * 26407 * (3361 * 2 ^ i) - 1).Prime) :
    2 * 26407 * (3361 * 2 ^ i) - 1 = 177507853 := by
  have hi : i < 5 := by
    by_contra! hi
    have hp2 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    omega
  interval_cases i
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 355015707) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 710031415) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1420062831) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 73 ∣ 2840125663) (by decide) (by decide) hp).elim

private theorem source_26407_smooth_cofactor {i j : ℕ} (hsmall : 2 ^ i * 41 ^ j < 83968)
    (hp : (2 * 26407 * (2 ^ i * 41 ^ j) - 1).Prime) :
    (2 * 26407 * (2 ^ i * 41 ^ j) - 1) ∈ ({52813, 13520383, 69291967, 1420485343} : Finset ℕ) := by
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 17) (l := 4) hsmall (by decide) (by decide)
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 105627) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 211255) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 422511) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 83 ∣ 845023) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1690047) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 3380095) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 6760191) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 27040767) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 54081535) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 108163071) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 216326143) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 432652287) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 865304575) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1730609151) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 59 ∣ 3461218303) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2165373) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 163 ∣ 4330747) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 8661495) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 17322991) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 34645983) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 138583935) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 277167871) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 554335743) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 1108671487) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2217342975) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 1013 ∣ 88780333) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 177560667) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 355121335) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 710242671) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2840970687) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 3639993693) (by decide) (by decide) hp).elim

/-- In the 33554167 branch, the only simple source of 26407 below
4434685951 that can remain is 1420485343. -/
theorem supplier_gap_26407_with_33554167 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith33554167 ⊆ P) (hp : p ∈ P) (hd : 26407 ∣ p + 1) :
    p = 1420485343 ∨ 4434685951 ≤ p := by
  by_cases hlarge : 4434685951 ≤ p
  · exact Or.inr hlarge
  have hpPrime := (hP p hp).1
  have hCore' := coreWith131071_subset_coreWith33554167.trans hCore
  have h1048447 := hCore (by decide : 1048447 ∈ coreWith33554167)
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier hpPrime (hP p hp).2 (by decide) hd
  have htsmall : t < 83968 := by clear * - ht hlarge; omega
  have hcofactor (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrt : r ∣ t) :=
    small_cofactor_prime hP E hm4 hCore' h1048447 hp (Or.inr rfl) ht htpos
      (htsmall.trans (by decide)) hr hr2 hrt
  have hpEq : p = 2 * 26407 * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  have hcut {s : ℕ} (hps : p = s) (hout : s ∉ coreWith33554167) : 1057208173 ≤ s :=
    additional_prime_bound_with_33554167 hP E hCore s (hps ▸ hp) hout
  by_cases h3361 : 3361 ∣ t
  · obtain ⟨k, hk⟩ := h3361
    obtain ⟨i, rfl⟩ := small_quotient_of_cofactor_eq_two_pow (by decide)
      (htsmall.trans (by decide)) hk htpos hcofactor
    rw [hk] at hpEq htsmall
    have heq := hpEq.trans (source_26407_with_3361_factor htsmall (hpEq ▸ hpPrime))
    exact ((by decide : ¬ 1057208173 ≤ 177507853) (hcut heq (by decide))).elim
  have hn26407 : ¬ 26407 ∣ t := by
    intro hdiv
    have hz : Nat.Prime 41 := by norm_num
    have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
      fun c hc hdiv => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdiv))
    obtain ⟨_, _, _, _, _, F6, _, _⟩ := facts hP hK E
    obtain ⟨k, hk⟩ := hdiv
    have hsq : 26407 * 26407 ∣ p + 1 := ⟨2 * k, by rw [ht, hk]; ring⟩
    exact F6 26407 (hP _ (hCore' (by decide))).1 (by decide) (by decide) p hp hsq
  obtain ⟨i, j, hform⟩ := cofactor_eq_two_pow_mul_41_pow htpos hcofactor h3361 hn26407
  rw [hform] at hpEq htsmall
  have hm := hpEq.symm ▸ source_26407_smooth_cofactor htsmall (hpEq ▸ hpPrime)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with ha | hb | hc | hd
  · exact ((by decide : ¬ 1057208173 ≤ 52813) (hcut ha (by decide))).elim
  · exact ((by decide : ¬ 1057208173 ≤ 13520383) (hcut hb (by decide))).elim
  · exact ((by decide : ¬ 1057208173 ≤ 69291967) (hcut hc (by decide))).elim
  · exact Or.inl hd

/-- The small source of 2096893 cannot coexist with the 33554167 core. -/
theorem supplier_bound_2096893_with_33554167 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith33554167 ⊆ P) (hp : p ∈ P) (hd : 2096893 ∣ p + 1) :
    7049754265 ≤ p := by
  refine (supplier_gap_2096893 hP E hm4 (coreWith131071_subset_coreWith33554167.trans hCore)
    hp hd).resolve_left fun heq => ?_
  exact (by decide : ¬ 1057208173 ≤ 343890451)
    (additional_prime_bound_with_33554167 hP E hCore 343890451 (heq ▸ hp) (by decide))

/-- The least source of 16777183 raises the cutoff further in the 33554167 branch. -/
theorem additional_prime_bound_with_2751458011 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith33554167 ⊆ P) (h2751458011 : 2751458011 ∈ P) :
    ∀ p ∈ P, p ∉ insert 2751458011 coreWith33554167 → 1716903749 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1716903748 : ℚ)) *
      ∏ q ∈ insert 2751458011 coreWith33554167, (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith33554167, coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  exact fun p hp hout => Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E
    (Finset.insert_subset h2751458011 hCore) hcap p hp hout)

/-- If the least source of 16777183 also occurs, the remaining small
possibility for a simple source of 26407 is excluded. -/
theorem supplier_bound_26407_with_2751458011 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith33554167 ⊆ P) (h2751458011 : 2751458011 ∈ P)
    (hp : p ∈ P) (hd : 26407 ∣ p + 1) : 4434685951 ≤ p := by
  refine (supplier_gap_26407_with_33554167 hP E hm4 hCore hp hd).resolve_left fun heq => ?_
  exact (by decide : ¬ 1716903749 ≤ 1420485343)
    (additional_prime_bound_with_2751458011 hP E hCore h2751458011 1420485343 (heq ▸ hp) (by decide))

end OMA.Erdos1052Z41With26407
