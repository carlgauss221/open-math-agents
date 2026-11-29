import Erdos1052H2Z41Branch1303

/-!
# The 3301 branch of the large H2 case z = 41

The modulus-20 condition forces a simple source of 3301.
The exceptional source 26407 leaves a much tighter cutoff for other primes.
-/

namespace OMA.Erdos1052Z41Source3301

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem no_root_of_two {m : ℕ} (hm4 : m % 4 = 2) (hm20 : m % 20 ≠ 10) :
    ¬ 3301 ∣ 2 ^ m + 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hu : (2 : ZMod 3301) ^ (132 : ℕ) = 454 := by decide
  have horder : orderOf ((2 : ZMod 3301) ^ (132 : ℕ)) = 5 := by
    rw [hu]
    exact orderOf_eq_prime (by decide : (454 : ZMod 3301) ^ (5 : ℕ) = 1) (by decide)
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) 3301).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod 3301) ^ m = -1 := eq_neg_of_add_eq_zero_left hz
  have hh : ((2 : ZMod 3301) ^ (132 : ℕ)) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hneg]
    decide
  have h5 := orderOf_dvd_of_pow_eq_one hh
  rw [horder] at h5
  exact hm20 (by omega)

private theorem no_root_of_41 {e : ℕ} (he : 2 ∣ e) : ¬ 3301 ∣ 1 + 41 ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hpow : ((41 : ZMod 3301) ^ (2 : ℕ)) ^ (825 : ℕ) = 1 := by decide
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (1 + 41 ^ (2 * k)) 3301).mpr hd
  push_cast at hz
  rw [pow_mul, add_comm] at hz
  have hneg : ((41 : ZMod 3301) ^ (2 : ℕ)) ^ k = -1 := eq_neg_of_add_eq_zero_left hz
  have h : (((41 : ZMod 3301) ^ (2 : ℕ)) ^ k) ^ (825 : ℕ) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hpow, one_pow]
  rw [hneg] at h
  exact (by decide : (-1 : ZMod 3301) ^ (825 : ℕ) ≠ 1) h

private theorem pure_form_bound {i j : ℕ} (hp : (3301 * (2 ^ i * 41 ^ j) - 1).Prime) :
    3301 * (2 ^ i * 41 ^ j) - 1 = 26407 ∨ 541363 ≤ 3301 * (2 ^ i * 41 ^ j) - 1 := by
  by_cases hj0 : j = 0
  · subst j
    rw [pow_zero, mul_one] at hp ⊢
    by_cases hi : 8 ≤ i
    · right
      have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hpow
      omega
    · interval_cases i <;> first | decide | norm_num at hp
  by_cases hj1 : j = 1
  · subst j
    rw [pow_one] at hp ⊢
    by_cases hi : 2 ≤ i
    · right
      have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hpow
      omega
    · interval_cases i <;> norm_num at hp
  right
  have hpow : 41 ^ 2 ≤ 41 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 1 ≤ (2 : ℕ) ^ i := pow_pos (by decide : 0 < (2 : ℕ)) i
  have hl := Nat.mul_le_mul hpos hpow
  norm_num at hl
  omega

private theorem simple_source_bound {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (h3301 : 3301 ∈ P) (hp : p ∈ P) (hd : 3301 ∣ p + 1) : p = 26407 ∨ 541363 ≤ p := by
  have hz : Nat.Prime 41 := by norm_num
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  obtain ⟨h3, h5, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  let S : Finset ℕ := {3, 5, 7, 13, 127, 163, 1303}
  have hS : S ⊆ P := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1285 : ℚ)) * ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  have hcut := OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hcap
  obtain ⟨M, hM⟩ := hd
  have hM0 : M ≠ 0 := by rintro rfl; omega
  by_cases hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ M → r = 41
  · obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hM0 hall
    have hEq : p = 3301 * (2 ^ i * 41 ^ j) - 1 := by rw [← hij, ← hM, Nat.add_sub_cancel]
    exact hEq ▸ pure_form_bound (hEq ▸ (hP p hp).1)
  push Not at hall
  obtain ⟨r, hr, hr2, hrdM, hr41⟩ := hall
  right
  by_contra! hsmall
  have hrd : r ∣ p + 1 := by rw [hM]; exact hrdM.mul_left _
  have hMeven : 2 ∣ M := by
    have hodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    have hmod : (p + 1) % 2 = 0 := by clear * - hodd; omega
    rw [hM, Nat.mul_mod, show 3301 % 2 = 1 by decide, one_mul, Nat.mod_mod] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  have h2r : 2 * r ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm) hMeven hrdM
  have hrsmall : r < 82 := by
    have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) h2r
    clear * - h hM hsmall
    omega
  have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
  have hrS : r ∈ S := by
    by_contra hns
    exact (not_lt_of_ge (show r ≤ 1285 by omega)) (hcut r hrP hns)
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hrS
  rcases hrS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h3src p hp hrd] at hM
    clear * - hM hM0
    omega
  · exact h5no p hp hrd
  · rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)] at hM
    clear * - hM hM0
    omega
  · rw [F3 13 (by decide) (by decide) (by decide) p hp 3301 h3301 hrd (by decide)] at hM
    clear * - hM
    omega
  all_goals omega

/-- A unique simple source of 3301 is 26407 or is at least 541363. -/
theorem source_of_3301 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm20 : m % 20 ≠ 10) (hm : 22 ≤ m) (he : 32 ≤ e) (he2 : 2 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (h3301 : 3301 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 3301 ∣ p + 1 ∧ (p = 26407 ∨ 541363 ≤ p) := by
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hc := (hP 3301 h3301).1
  have hd : 3301 ∣ (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) h3301).mul_left _
  have hleft : ¬ 3301 ∣ (2 ^ m + 1) * (1 + 41 ^ e) := by
    rw [hc.dvd_mul]
    exact fun h => h.elim (no_root_of_two hm4 hm20) (no_root_of_41 he2)
  obtain ⟨p, hp, hpdiv⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp ((hc.dvd_mul.mp hd).resolve_left hleft)
  exact ⟨p, ⟨hp, hpdiv, simple_source_bound hP hzP E hm4 hm he h127 h163 hn103 h3301 hp hpdiv⟩,
    fun q hq => F3 _ hc (by decide) (by decide) q hq.1 p hp hq.2.1 hpdiv⟩

/-- If 26407 is the source of 3301, every additional prime is at least 57830. -/
theorem cutoff_of_26407 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P) :
    ∀ p ∈ P, p ∉ ({3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 26407} : Finset ℕ) → 57830 ≤ p := by
  have hz : Nat.Prime 41 := by norm_num
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  have h8191 := (OMA.Erdos1052Z41TwoAlternatives.requires_2131_or_8191
    hP hzP E hm4 hm he h127 h163 hn103).resolve_left hn2131
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  let S : Finset ℕ := {3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 26407}
  have hS : S ⊆ P := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcap : (2 : ℚ) ≤ (1 + 1 / (57829 : ℚ)) * ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  exact OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hcap

private theorem no_root_of_odd_period {c a i t : ℕ} (ht : Odd t)
    (hunit : (a : ZMod c) ^ t = 1) (hne : (-1 : ZMod c) ≠ 1) : ¬ c ∣ a ^ i + 1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (a ^ i + 1) c).mpr hd
  push_cast at hz
  have hneg : (a : ZMod c) ^ i = -1 := eq_neg_of_add_eq_zero_left hz
  have hpow : ((a : ZMod c) ^ i) ^ t = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hunit, one_pow]
  rw [hneg, ht.neg_pow, one_pow] at hpow
  exact hne hpow

private theorem pure_26407_bound {i j : ℕ} (hp : (26407 * (2 ^ i * 41 ^ j) - 1).Prime) :
    26407 * (2 ^ i * 41 ^ j) - 1 = 52813 ∨ 13520383 ≤ 26407 * (2 ^ i * 41 ^ j) - 1 := by
  by_cases hj0 : j = 0
  · subst j
    rw [pow_zero, mul_one] at hp ⊢
    by_cases hi : 9 ≤ i
    · right
      have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hpow
      omega
    · interval_cases i <;> first | decide | norm_num at hp
  by_cases hj1 : j = 1
  · subst j
    rw [pow_one] at hp ⊢
    by_cases hi : 4 ≤ i
    · right
      have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hpow
      omega
    · interval_cases i <;> norm_num at hp
  right
  have hpow : 41 ^ 2 ≤ 41 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 1 ≤ (2 : ℕ) ^ i := pow_pos (by decide : 0 < (2 : ℕ)) i
  have hl := Nat.mul_le_mul hpos hpow
  norm_num at hl
  omega

set_option maxHeartbeats 2500000 in
private theorem source_26407_bound {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (hp : p ∈ P) (hpdiv : 26407 ∣ p + 1) : 13520383 ≤ p := by
  have hz : Nat.Prime 41 := by norm_num
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := F1 13 (by decide) (by decide) (by decide) 3301 h3301 (by decide)
  have hcut := cutoff_of_26407 hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407
  obtain ⟨M, hM⟩ := hpdiv
  have hM0 : M ≠ 0 := by rintro rfl; omega
  by_cases hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ M → r = 41
  · obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hM0 hall
    have hEq : p = 26407 * (2 ^ i * 41 ^ j) - 1 := by rw [← hij, ← hM, Nat.add_sub_cancel]
    rcases pure_26407_bound (hEq ▸ (hP p hp).1) with hnear | hfar
    · have hnear' : p = 52813 := hEq.trans hnear
      exact ((by decide : ¬ 57830 ≤ (52813 : ℕ)) (hcut 52813 (hnear' ▸ hp) (by decide))).elim
    · exact hEq ▸ hfar
  push Not at hall
  obtain ⟨r, hr, hr2, hrdM, hr41⟩ := hall
  by_contra! hsmall
  have hrd : r ∣ p + 1 := by rw [hM]; exact hrdM.mul_left _
  have hMeven : 2 ∣ M := by
    have hodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    have hmod : (p + 1) % 2 = 0 := by clear * - hodd; omega
    rw [hM, Nat.mul_mod, show 26407 % 2 = 1 by decide, one_mul, Nat.mod_mod] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  have h2r : 2 * r ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm) hMeven hrdM
  have hrsmall : r < 256 := by
    have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) h2r
    clear * - h hM hsmall
    omega
  have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
  have hrS : r ∈ ({3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 26407} : Finset ℕ) := by
    by_contra hns
    exact (not_le_of_gt (show r < 57830 by omega)) (hcut r hrP hns)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrS
  rcases hrS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h3src p hp hrd] at hM
    clear * - hM hM0
    omega
  · exact h5no p hp hrd
  · rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)] at hM
    clear * - hM hM0
    omega
  · rw [F3 13 (by decide) (by decide) (by decide) p hp 3301 h3301 hrd (by decide)] at hM
    clear * - hM hM0
    omega
  · rw [F3 127 (by decide) (by decide) (by decide) p hp 3301 h3301 hrd (by decide)] at hM
    clear * - hM hM0
    omega
  · rw [F3 163 (by decide) (by decide) (by decide) p hp 1303 h1303 hrd (by decide)] at hM
    clear * - hM hM0
    omega
  all_goals clear * - hrsmall; omega

set_option maxHeartbeats 1500000 in
/-- The next simple source above 26407 is at least 13520383. -/
theorem source_of_26407 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (he2 : 2 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 26407 ∣ p + 1 ∧ 13520383 ≤ p := by
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hc := (hP 26407 h26407).1
  have hd : 26407 ∣ (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) h26407).mul_left _
  have hTwo : ¬ 26407 ∣ 2 ^ m + 1 :=
    no_root_of_odd_period (t := 1467) (by decide) (by decide) (by decide)
  have hOddPrime : ¬ 26407 ∣ 1 + 41 ^ e := by
    obtain ⟨k, rfl⟩ := he2
    rw [add_comm, pow_mul]
    exact no_root_of_odd_period (a := 41 ^ 2) (t := 1467) (by decide) (by decide) (by decide)
  have hleft : ¬ 26407 ∣ (2 ^ m + 1) * (1 + 41 ^ e) := by
    rw [hc.dvd_mul]
    exact fun h => h.elim hTwo hOddPrime
  obtain ⟨p, hp, hpdiv⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp ((hc.dvd_mul.mp hd).resolve_left hleft)
  exact ⟨p, ⟨hp, hpdiv, source_26407_bound hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407 hp hpdiv⟩,
    fun q hq => F3 _ hc (by decide) (by decide) q hq.1 p hp hq.2.1 hpdiv⟩

set_option maxHeartbeats 1500000 in
/-- The two possible sizes of the source of 3301, and the restrictions in the 26407 branch. -/
theorem source_and_cutoff_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (h20 : padicValNat 2 n % 20 ≠ 10) (ha : 21 < padicValNat 2 n)
    (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) :
    (∃! p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 41 ∧ 3301 ∣ p + 1 ∧ (p = 26407 ∨ 541363 ≤ p)) ∧
    (26407 ∣ n → (¬ 41983 ∣ n) ∧ (¬ 52813 ∣ n) ∧ (¬ 53791 ∣ n) ∧
      (∃! p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 41 ∧ 26407 ∣ p + 1 ∧ 13520383 ≤ p)) := by
  have hd3301 := OMA.Erdos1052Z41TwoAlternatives.divisor_3301_of_3361_of_large_h2 h hS he h4 ha hn2131 hd3361
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hd103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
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
      fun hpz => hp41 (Finset.mem_singleton.mp hpz)⟩
  have lift_unique (Q : ℕ → Prop) (hQ : ∃! p : ℕ, p ∈ P ∧ Q p) :
      ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 41 ∧ Q p := by
    obtain ⟨p, ⟨hp, hQp⟩, huniq⟩ := hQ
    refine ⟨p, ⟨(hP p hp).1, dvd_of_mem p hp, (hP p hp).2, fun heq => hzP (heq ▸ hp), hQp⟩, ?_⟩
    intro q hq
    exact huniq q ⟨mem_of_dvd q hq.1 hq.2.2.1 hq.2.2.2.1 hq.2.1, hq.2.2.2.2⟩
  have he2 : 2 ≤ n.factorization 41 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
  have hedvd : 32 ∣ n.factorization 41 := Nat.dvd_of_mod_eq_zero he
  have he32 := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) he2) hedvd
  have heven : 2 ∣ n.factorization 41 := (by decide : 2 ∣ 32).trans hedvd
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127
  have h163 := mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163
  have hn103 : 103 ∉ P := fun h => hd103 (dvd_of_mem 103 h)
  have hn' : 2131 ∉ P := fun h => hn2131 (dvd_of_mem 2131 h)
  have h3361 := mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd3361
  have h3301 := mem_of_dvd 3301 (by norm_num) (by decide) (by decide) hd3301
  refine ⟨lift_unique _ (source_of_3301 hP hzP E h4 h20 (Nat.succ_le_of_lt ha) he32 heven h127 h163 hn103 h3301), ?_⟩
  intro hd26407
  have h26407 := mem_of_dvd 26407 (by norm_num) (by decide) (by decide) hd26407
  have hcut := cutoff_of_26407 hP hzP E h4 (Nat.succ_le_of_lt ha) he32 h127 h163 hn103 hn' h3361 h3301 h26407
  have no_small (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp41 : p ≠ 41)
      (hnot : p ∉ ({3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 26407} : Finset ℕ)) (hsm : ¬ 57830 ≤ p) :
      ¬ p ∣ n := fun hd => hsm (hcut p (mem_of_dvd p hp hp2 hp41 hd) hnot)
  exact ⟨no_small 41983 (by norm_num) (by decide) (by decide) (by decide) (by decide),
    no_small 52813 (by norm_num) (by decide) (by decide) (by decide) (by decide),
    no_small 53791 (by norm_num) (by decide) (by decide) (by decide) (by decide),
    lift_unique _ (source_of_26407 hP hzP E h4 (Nat.succ_le_of_lt ha) he32 heven h127 h163 hn103 hn' h3361 h3301 h26407)⟩

#print axioms source_of_3301
#print axioms cutoff_of_26407
#print axioms source_of_26407
#print axioms source_and_cutoff_of_large_h2

end OMA.Erdos1052Z41Source3301
