import Erdos1052H2Z41Source1303

/-!
# A source of 17053 in the large H2 case z = 41

The modulus-28 condition rules out 17053 in the factor `2^m + 1`.
The repeatedly occurring prime 41 cannot supply it either when `32 ∣ e`.
-/

namespace OMA.Erdos1052Z41Source17053

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem no_root_of_two {m : ℕ} (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) :
    ¬ 17053 ∣ 2 ^ m + 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hu : (2 : ZMod 17053) ^ (2436 : ℕ) = 3839 := by decide
  have horder : orderOf ((2 : ZMod 17053) ^ (2436 : ℕ)) = 7 := by
    rw [hu]
    exact orderOf_eq_prime (by decide : (3839 : ZMod 17053) ^ (7 : ℕ) = 1) (by decide)
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) 17053).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod 17053) ^ m = -1 := eq_neg_of_add_eq_zero_left hz
  have hh : ((2 : ZMod 17053) ^ (2436 : ℕ)) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hneg]
    decide
  have h7 := orderOf_dvd_of_pow_eq_one hh
  rw [horder] at h7
  exact hm28 (by omega)

private theorem no_root_of_41 {e : ℕ} (he : 32 ∣ e) : ¬ 17053 ∣ 1 + 41 ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hpow : ((41 : ZMod 17053) ^ (32 : ℕ)) ^ (203 : ℕ) = 1 := by decide
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (1 + 41 ^ (32 * k)) 17053).mpr hd
  push_cast at hz
  rw [pow_mul, add_comm] at hz
  have hneg : ((41 : ZMod 17053) ^ (32 : ℕ)) ^ k = -1 := eq_neg_of_add_eq_zero_left hz
  have h : (((41 : ZMod 17053) ^ (32 : ℕ)) ^ k) ^ (203 : ℕ) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hpow, one_pow]
  rw [hneg] at h
  exact (by decide : (-1 : ZMod 17053) ^ (203 : ℕ) ≠ 1) h

/-- Under the modulus-28 condition, 17053 has a unique simple source. -/
theorem source_exists_unique {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) (he : 32 ∣ e) (h17053 : 17053 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 17053 ∣ p + 1 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hc := (hP 17053 h17053).1
  have hd : 17053 ∣ (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) h17053).mul_left _
  have hleft : ¬ 17053 ∣ (2 ^ m + 1) * (1 + 41 ^ e) := by
    rw [hc.dvd_mul]
    exact fun hd => hd.elim (no_root_of_two hm4 hm28) (no_root_of_41 he)
  obtain ⟨p, hp, hpdiv⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp ((hc.dvd_mul.mp hd).resolve_left hleft)
  exact ⟨p, ⟨hp, hpdiv⟩, fun q hq => F3 _ hc (by decide) (by decide) q hq.1 p hp hq.2 hpdiv⟩

private theorem pure_form_bound {i j : ℕ} (hp : (17053 * (2 ^ i * 41 ^ j) - 1).Prime) :
    11186767 ≤ 17053 * (2 ^ i * 41 ^ j) - 1 := by
  by_cases hj0 : j = 0
  · subst j
    rw [pow_zero, mul_one] at hp ⊢
    by_cases hi : 10 ≤ i
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hpow
      omega
    · interval_cases i <;> norm_num at hp
  by_cases hj1 : j = 1
  · subst j
    rw [pow_one] at hp ⊢
    by_cases hi : 4 ≤ i
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hpow
      omega
    · interval_cases i <;> norm_num at hp
  have hpow : 41 ^ 2 ≤ 41 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 1 ≤ (2 : ℕ) ^ i := pow_pos (by decide : 0 < (2 : ℕ)) i
  have hl := Nat.mul_le_mul hpos hpow
  norm_num at hl
  omega

set_option maxHeartbeats 1000000 in
/-- In the branch where 8527 supplies 13, all simple sources of 17053 are at least 11186767. -/
theorem simple_source_bound {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (h8527 : 8527 ∈ P) (hp : p ∈ P) (hd : 17053 ∣ p + 1) : 11186767 ≤ p := by
  by_contra! hsmall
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
    have hEq : p = 17053 * (2 ^ i * 41 ^ j) - 1 := by rw [← hij, ← hM, Nat.add_sub_cancel]
    exact (not_le_of_gt hsmall) (hEq ▸ pure_form_bound (hEq ▸ (hP p hp).1))
  push Not at hall
  obtain ⟨r, hr, hr2, hrdM, hr41⟩ := hall
  have hrd : r ∣ p + 1 := by rw [hM]; exact hrdM.mul_left _
  have hMeven : 2 ∣ M := by
    have hodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    have hmod : (p + 1) % 2 = 0 := by clear * - hodd; omega
    rw [hM, Nat.mul_mod, show 17053 % 2 = 1 by decide, one_mul, Nat.mod_mod] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  have h2r : 2 * r ∣ M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm) hMeven hrdM
  have hrsmall : r < 328 := by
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
  · rw [F3 13 (by decide) (by decide) (by decide) p hp 8527 h8527 hrd (by decide)] at hM
    clear * - hM hM0
    omega
  · obtain ⟨k, hk⟩ := h2r
    have hkOptions : k = 1 ∨ k = 2 := by norm_num at hk; clear * - hk hM hsmall; omega
    rcases hkOptions with rfl | rfl
    · have hpEq : p = 4331461 := by norm_num at hk; clear * - hk hM hsmall; omega
      exact (Nat.not_prime_of_dvd_of_lt (by decide : 337 ∣ 4331461) (by decide) (by decide)) (hpEq ▸ (hP p hp).1)
    · have hpEq : p = 8662923 := by norm_num at hk; clear * - hk hM hsmall; omega
      exact (by norm_num : ¬ Nat.Prime 8662923) (hpEq ▸ (hP p hp).1)
  · rw [F3 163 (by decide) (by decide) (by decide) p hp 1303 h1303 hrd (by decide)] at hM
    clear * - hM hM0
    omega
  · clear * - hrsmall
    omega

set_option maxHeartbeats 1500000 in
/-- In this large H2 branch, 17053 has a unique simple source at least 11186767. -/
theorem simple_source_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (h28 : padicValNat 2 n % 28 ≠ 14) (ha : 21 < padicValNat 2 n)
    (h8527 : 8527 ∣ n) (h17053 : 17053 ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 41 ∧ 17053 ∣ p + 1 ∧ 11186767 ≤ p := by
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
  have hd32 : 32 ∣ n.factorization 41 := Nat.dvd_of_mod_eq_zero he
  have he32 : 32 ≤ n.factorization 41 := by
    have he2 : 2 ≤ n.factorization 41 :=
      (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
    exact Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) he2) hd32
  obtain ⟨p, ⟨hp, hdp⟩, huniq⟩ := source_exists_unique hP E h4 h28 hd32
    (mem_of_dvd 17053 (by norm_num) (by decide) (by decide) h17053)
  have hpBound := simple_source_bound hP hzP E h4 (Nat.succ_le_of_lt ha) he32
    (mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127)
    (mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163)
    (fun hp => hd103 (dvd_of_mem 103 hp))
    (mem_of_dvd 8527 (by norm_num) (by decide) (by decide) h8527) hp hdp
  refine ⟨p, ⟨(hP p hp).1, dvd_of_mem p hp, (hP p hp).2, ?_, hdp, hpBound⟩, ?_⟩
  · intro heq
    exact hzP (heq ▸ hp)
  · intro q hq
    exact huniq q ⟨mem_of_dvd q hq.1 hq.2.2.1 hq.2.2.2.1 hq.2.1, hq.2.2.2.2.1⟩

#print axioms source_exists_unique
#print axioms simple_source_bound
#print axioms simple_source_of_large_h2

end OMA.Erdos1052Z41Source17053
