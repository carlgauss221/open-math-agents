import Erdos1052H2Z53With6781

/-!
# Bounds from the forced simple primes in the Erdős 1052 branch with 43783

The primes in the forced set contribute 57 factors of 2 through their successors.
They also leave room only for additional simple primes at least 107647.
-/

namespace OMA.Erdos1052Z53With421.Saturated43783

open scoped BigOperators
open Branch6781 (mem_13567_of_mem_6781 mem_131071_of_mem_43783 mem_216991_of_mem_43783)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The forced simple primes when 3391, 6781 and 43783 occur. -/
def core : Finset ℕ := {3, 5, 7, 13, 127, 211, 421, 3391, 6781, 13567, 43783, 131071, 216991}

/-- Every prime of the saturated core occurs in the 43783 branch. -/
theorem core_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) : core ⊆ P := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := F1 13 (by norm_num) (by decide) (by decide) 43783 h43783 (by decide)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h211 := F1 211 (by norm_num) (by decide) (by decide) 421 h421 (by decide)
  have h13567 := mem_13567_of_mem_6781 hP hzP E hm4 hm he h127 h421 h3391 h6781
  have h131071 := mem_131071_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783
  have h216991 := mem_216991_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783
  intro p hp
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Once the core is present, every additional simple prime is at least 107647. -/
theorem additional_prime_bound {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hS : core ⊆ P) : ∀ p ∈ P, p ∉ core → 107647 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (107646 : ℚ)) * ∏ p ∈ core, (1 + 1 / (p : ℚ)) := by
    norm_num [core, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hS hcut p hp hn)

/-- If both 430783 and 524287 are present, the remaining simple primes are at least 197592. -/
theorem additional_prime_bound_with_430783_and_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hS : core ⊆ P) (h430783 : 430783 ∈ P) (h524287 : 524287 ∈ P) :
    ∀ p ∈ P, p ∉ insert 430783 (insert 524287 core) → 197592 ≤ p := by
  have hU := Finset.insert_subset h430783 (Finset.insert_subset h524287 hS)
  have hcut : (2 : ℚ) ≤ (1 + 1 / (197591 : ℚ)) *
      ∏ p ∈ insert 430783 (insert 524287 core), (1 + 1 / (p : ℚ)) := by
    norm_num [core, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hU hcut p hp hn)

/-- The known simple successors contribute 57 factors of two. -/
theorem exponent_ge_58 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : core ⊆ P) : 58 ≤ m := by
  have hdivS : 2 ^ 57 ∣ ∏ p ∈ core, (p + 1) := by
    norm_num [core, Finset.prod_insert, Finset.prod_singleton]
  have hdivP := hdivS.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
  have h53even : 2 ∣ 1 + 53 ^ e := by
    have h53odd : Odd (53 ^ e) := (show Odd (53 : ℕ) by decide).pow
    obtain ⟨k, hk⟩ := h53odd
    exact ⟨k + 1, by omega⟩
  have hdiv : 2 ^ (57 + 1) ∣ 2 ^ (m + 1) * (53 ^ e * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E, mul_assoc, pow_succ, mul_comm (2 ^ 57) 2]
    exact (mul_dvd_mul h53even hdivP).mul_left _
  have hno_two : ¬ 2 ∣ 53 ^ e * ∏ p ∈ P, p := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 2 ∣ (53 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
    · obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
      exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hdp).symm
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hno_two).pow_left (57 + 1)
  have hpower : 2 ^ (57 + 1) ∣ 2 ^ (m + 1) := hcop.dvd_of_dvd_mul_right hdiv
  have h := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hpower
  omega

/-- For the original integer n, the saturated branch forces an exponent of at least 58. -/
theorem large_h2_exponent_ge_58_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 58 ≤ padicValNat 2 n := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩⟩,
      Finset.notMem_singleton.mpr hp53⟩
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he4 : 4 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact exponent_ge_58 hP E h4 (core_subset hP hzP E h4 ha22 he4 h127 h421 h3391 h6781 h43783)


open Branch6781 (mem_433981_of_mem_43783 mem_524287_of_mem_43783)

/-- The saturated core after adjoining the divisors 433981 and 524287. -/
def extendedCore : Finset ℕ := insert 433981 (insert 524287 core)

/-- The product balance forces the extended core. -/
theorem extended_core_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) : extendedCore ⊆ P :=
  Finset.insert_subset
    (mem_433981_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783)
    (Finset.insert_subset
      (mem_524287_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783)
      (core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783))

/-- Any other simple prime is at least 196926. -/
theorem additional_prime_bound_extended {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hS : extendedCore ⊆ P) : ∀ p ∈ P, p ∉ extendedCore → 196926 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (196925 : ℚ)) *
      ∏ p ∈ extendedCore, (1 + 1 / (p : ℚ)) := by
    norm_num [extendedCore, core, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hS hcut p hp hn)

/-- With 430783 present, the remaining simple primes are at least 362754. -/
theorem additional_prime_bound_extended_with_430783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hS : extendedCore ⊆ P) (h430783 : 430783 ∈ P) :
    ∀ p ∈ P, p ∉ insert 430783 extendedCore → 362754 ≤ p := by
  have hU := Finset.insert_subset h430783 hS
  have hcut : (2 : ℚ) ≤ (1 + 1 / (362753 : ℚ)) *
      ∏ p ∈ insert 430783 extendedCore, (1 + 1 / (p : ℚ)) := by
    norm_num [extendedCore, core, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hU hcut p hp hn)

/-- The extended core contributes 77 factors of two through its successors. -/
theorem exponent_ge_78 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) : 78 ≤ m := by
  have hdivS : 2 ^ 77 ∣ ∏ p ∈ extendedCore, (p + 1) := by
    norm_num [extendedCore, core, Finset.prod_insert, Finset.prod_singleton]
  have hdivP := hdivS.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
  have h53even : 2 ∣ 1 + 53 ^ e := by
    have h53odd : Odd (53 ^ e) := (show Odd (53 : ℕ) by decide).pow
    obtain ⟨k, hk⟩ := h53odd
    exact ⟨k + 1, by omega⟩
  have hdiv : 2 ^ (77 + 1) ∣ 2 ^ (m + 1) * (53 ^ e * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E, mul_assoc, pow_succ, mul_comm (2 ^ 77) 2]
    exact (mul_dvd_mul h53even hdivP).mul_left _
  have hno_two : ¬ 2 ∣ 53 ^ e * ∏ p ∈ P, p := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 2 ∣ (53 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
    · obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
      exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hdp).symm
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hno_two).pow_left (77 + 1)
  have hpower : 2 ^ (77 + 1) ∣ 2 ^ (m + 1) := hcop.dvd_of_dvd_mul_right hdiv
  have h := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hpower
  omega

private theorem pow_add_one_dvd_of_dvd_half {m d : ℕ} (hm : m % 4 = 2)
    (hd : d ∣ m / 2) : 4 ^ d + 1 ∣ 2 ^ m + 1 := by
  obtain ⟨k, hk⟩ := hd
  have ho : Odd (d * k) := Nat.odd_iff.mpr (by omega)
  have h := Odd.nat_add_dvd_pow_add_pow (4 ^ d) 1 (Nat.Odd.of_mul_right ho)
  rw [one_pow] at h
  have hmk : m = 2 * (d * k) := by omega
  rw [hmk, pow_mul, pow_mul]
  exact h

/-- Eleven prime indices are incompatible with the extended core. -/
theorem excluded_indices_extended {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) :
    ∀ d ∈ ({5,7,41,43,47,53,59,61,67,71,73} : Finset ℕ), ¬ d ∣ m / 2 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  have hcut := additional_prime_bound_extended hP E hS
  have forbid (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hd : p ∣ 4 ^ d + 1) (hout : p ∉ extendedCore) (hlt : p < 196926) :
      ¬ d ∣ m / 2 := fun h =>
    (not_lt_of_ge (hcut p (F2 p hp hp2 hp53 (hd.trans (pow_add_one_dvd_of_dvd_half hm4 h))) hout)) hlt
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid 5 41 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 7 29 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 41 10169 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 43 173 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 47 3761 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp := F2 15358129 (by norm_num) (by decide) (by decide)
      ((by decide : 15358129 ∣ 4 ^ 53 + 1).trans (pow_add_one_dvd_of_dvd_half hm4 hd))
    have hq := F1 1535813 (by norm_num) (by decide) (by decide) 15358129 hp (by decide)
    have hr := F1 17 (by norm_num) (by decide) (by decide) 1535813 hq (by decide)
    exact (by decide : ¬ 196926 ≤ (17 : ℕ)) (hcut 17 hr (by decide))
  · exact forbid 59 1181 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 61 733 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 67 269 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 71 569 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 73 293 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The forced successors and forbidden indices imply m ≥ 158. -/
theorem exponent_ge_158 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) (h43783 : 43783 ∈ P) : 158 ≤ m := by
  have h78 := exponent_ge_78 hP E hm4 hS
  have h3 := OMA.Erdos1052Z53With421.BranchAbundanceLower.three_not_dvd_half_of_supplier_13
    hP E hm4 h43783 (by decide)
  have hI := excluded_indices_extended hP E hm4 hS
  by_contra! hsmall
  have hvalues : m / 2 ∈ ({39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71,73,75,77} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hno (d k : ℕ) (hd : d ∈ ({5,7,41,43,47,53,59,61,67,71,73} : Finset ℕ))
      (hdk : d ∣ k) (hk : m / 2 = k) : False :=
    hI d hd (hk ▸ hdk)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvalues
  rcases hvalues with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · exact h3 (hk ▸ (by decide : 3 ∣ (39 : ℕ)))
  · exact hno 41 41 (by decide) (by decide) hk
  · exact hno 43 43 (by decide) (by decide) hk
  · exact h3 (hk ▸ (by decide : 3 ∣ (45 : ℕ)))
  · exact hno 47 47 (by decide) (by decide) hk
  · exact hno 7 49 (by decide) (by decide) hk
  · exact h3 (hk ▸ (by decide : 3 ∣ (51 : ℕ)))
  · exact hno 53 53 (by decide) (by decide) hk
  · exact hno 5 55 (by decide) (by decide) hk
  · exact h3 (hk ▸ (by decide : 3 ∣ (57 : ℕ)))
  · exact hno 59 59 (by decide) (by decide) hk
  · exact hno 61 61 (by decide) (by decide) hk
  · exact h3 (hk ▸ (by decide : 3 ∣ (63 : ℕ)))
  · exact hno 5 65 (by decide) (by decide) hk
  · exact hno 67 67 (by decide) (by decide) hk
  · exact h3 (hk ▸ (by decide : 3 ∣ (69 : ℕ)))
  · exact hno 71 71 (by decide) (by decide) hk
  · exact hno 73 73 (by decide) (by decide) hk
  · exact h3 (hk ▸ (by decide : 3 ∣ (75 : ℕ)))
  · exact hno 7 77 (by decide) (by decide) hk

/-- Further prime indices excluded by the cutoff of the extended core. -/
theorem additional_excluded_indices {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) :
    ∀ d ∈ ({11,13,17,19,23,29,31,37,79,83,89,97,101,103,107,
      109,113,127,131,137,139,149} : Finset ℕ), ¬ d ∣ m / 2 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  have hcut := additional_prime_bound_extended hP E hS
  have root_mem (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hdp : p ∣ 4 ^ d + 1) (hd : d ∣ m / 2) : p ∈ P :=
    F2 p hp hp2 hp53 (hdp.trans (pow_add_one_dvd_of_dvd_half hm4 hd))
  have forbid (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hdp : p ∣ 4 ^ d + 1) (hout : p ∉ extendedCore) (hlt : p < 196926) : ¬ d ∣ m / 2 :=
    fun hd => (not_lt_of_ge (hcut p (root_mem d p hp hp2 hp53 hdp hd) hout)) hlt
  have forbid_next (d p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hdp : p ∣ 4 ^ d + 1) (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ∉ ({53} : Finset ℕ))
      (hdq : q ∣ p + 1) (hout : q ∉ extendedCore) (hlt : q < 196926) : ¬ d ∣ m / 2 := by
    intro hd
    have hqP := F1 q hq hq2 hq53 p (root_mem d p hp hp2 hp53 hdp hd) hdq
    exact (not_lt_of_ge (hcut q hqP hout)) hlt
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid 11 397 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 13 157 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 17 137 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 19 229 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 23 277 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid_next 29 107367629 8501 (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 31 5581 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 37 149 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 79 317 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 83 997 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 89 1069 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 97 389 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 101 809 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 103 41201 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 107 857 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 109 5669 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 113 58309 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 127 509 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid_next 131 642811237 10937 (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 137 189061 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 139 557 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 149 1789 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- In the extended branch, half the exponent has no prime factor below 151. -/
theorem prime_index_ge_151 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) (h43783 : 43783 ∈ P)
    {d : ℕ} (hd : d.Prime) (hdm : d ∣ m / 2) : 151 ≤ d := by
  by_contra! hsmall
  have cover : ∀ j : Fin 151, (j : ℕ).Prime →
      (j : ℕ) = 2 ∨ (j : ℕ) = 3 ∨
      (j : ℕ) ∈ ({5,7,41,43,47,53,59,61,67,71,73} : Finset ℕ) ∨
      (j : ℕ) ∈ ({11,13,17,19,23,29,31,37,79,83,89,97,101,103,107,
        109,113,127,131,137,139,149} : Finset ℕ) := by decide
  rcases cover ⟨d, hsmall⟩ hd with htwo | hthree | hlong | hmore
  · rw [show d = 2 from htwo] at hdm
    obtain ⟨k, hk⟩ := hdm
    omega
  · exact OMA.Erdos1052Z53With421.BranchAbundanceLower.three_not_dvd_half_of_supplier_13
      hP E hm4 h43783 (by decide) ((show d = 3 from hthree) ▸ hdm)
  · exact excluded_indices_extended hP E hm4 hS d hlong hdm
  · exact additional_excluded_indices hP E hm4 hS d hmore hdm

/-- The extended core forces an exponent of at least 302. -/
theorem exponent_ge_302 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) (h43783 : 43783 ∈ P) : 302 ≤ m := by
  have h78 := exponent_ge_78 hP E hm4 hS
  have hne1 : m / 2 ≠ 1 := by omega
  have hpos : 0 < m / 2 := by omega
  have hmin := prime_index_ge_151 hP E hm4 hS h43783
    (Nat.minFac_prime hne1) (Nat.minFac_dvd (m / 2))
  have hle := Nat.minFac_le hpos
  omega

/-- For the original integer n, the extended branch forces an exponent of at least 302. -/
theorem large_h2_exponent_ge_302_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 302 ≤ padicValNat 2 n := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩⟩,
      Finset.notMem_singleton.mpr hp53⟩
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he4 : 4 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact exponent_ge_302 hP E h4
    (extended_core_subset hP hzP E h4 ha22 he4 h127 h421 h3391 h6781 h43783) h43783

/-- For the original integer n, the extended branch also gives the earlier bound of 158. -/
theorem large_h2_exponent_ge_158_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 158 ≤ padicValNat 2 n :=
  le_trans (by decide) (large_h2_exponent_ge_302_of_43783 h hS he h4 ha hd3391 hd6781 hd43783)

end OMA.Erdos1052Z53With421.Saturated43783
