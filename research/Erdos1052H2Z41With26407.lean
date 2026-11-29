import Erdos1052H2Z41Source3301

/-!
# The 26407 branch for Erdős 1052 with z = 41

The primes 3301 and 26407 already supply several small primes. The
cutoff for all remaining simple primes then implies that 3361 has a
unique simple supplier of at least 141108223.
-/

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq two_pow_of_no_odd_prime kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem no_binary_root {m : ℕ} (hm : m % 4 = 2) : ¬ 3361 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 2 := ⟨m / 4, by omega⟩
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ (4 * k + 2) + 1) 3361).mpr hd
  push_cast at hz
  have hneg := eq_neg_of_add_eq_zero_left hz
  rw [pow_add, pow_mul] at hneg
  have hp := congrArg (fun x : ZMod 3361 => x ^ (42 : ℕ)) hneg
  have hcycle : ((2 : ZMod 3361) ^ (4 : ℕ)) ^ (42 : ℕ) = 1 := by decide
  rw [mul_pow, ← pow_mul, Nat.mul_comm k 42, pow_mul, hcycle, one_pow, one_mul] at hp
  exact (by decide : ((2 : ZMod 3361) ^ (2 : ℕ)) ^ (42 : ℕ) ≠ (-1 : ZMod 3361) ^ (42 : ℕ)) hp

private theorem no_repeated_root {e : ℕ} (he : 32 ∣ e) : ¬ 3361 ∣ 1 + 41 ^ e := by
  obtain ⟨k, rfl⟩ := he
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (1 + 41 ^ (32 * k)) 3361).mpr hd
  push_cast at hz
  rw [pow_mul, add_comm] at hz
  have hneg := eq_neg_of_add_eq_zero_left hz
  have hp := congrArg (fun x : ZMod 3361 => x ^ (21 : ℕ)) hneg
  have hcycle : ((41 : ZMod 3361) ^ (32 : ℕ)) ^ (21 : ℕ) = 1 := by decide
  rw [← pow_mul, Nat.mul_comm k 21, pow_mul, hcycle, one_pow] at hp
  exact (by decide : (1 : ZMod 3361) ≠ (-1 : ZMod 3361) ^ (21 : ℕ)) hp

private theorem pure_form_bound {i j : ℕ} (hp : (3361 * (2 ^ i * 41 ^ j) - 1).Prime) :
    141108223 ≤ 3361 * (2 ^ i * 41 ^ j) - 1 := by
  by_cases hj : j = 0
  · subst j
    by_cases hi : 16 ≤ i
    · have hp2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hp2 ⊢
      omega
    interval_cases i <;> norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] at hp
  by_cases hj : j = 1
  · subst j
    by_cases hi : 10 ≤ i
    · have hp2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hp2 ⊢
      omega
    interval_cases i <;> norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] at hp
  by_cases hj : j = 2
  · subst j
    by_cases hi : 5 ≤ i
    · have hp2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hp2 ⊢
      omega
    interval_cases i <;> norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] at hp
  have h41 : (41 : ℕ) ^ 3 ≤ 41 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 1 ≤ (2 : ℕ) ^ i := pow_pos (by decide : 0 < (2 : ℕ)) i
  have hmul := Nat.mul_le_mul h2 h41
  norm_num at hmul
  omega

private theorem mixed_1303_bound {i : ℕ} (hp : (3361 * (1303 * 2 ^ i) - 1).Prime) :
    141108223 ≤ 3361 * (1303 * 2 ^ i) - 1 := by
  by_cases hi : 6 ≤ i
  · have hp2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    norm_num at hp2
    omega
  interval_cases i <;> norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] at hp

private theorem mixed_8191_bound {i : ℕ} (hp : (3361 * (8191 * 2 ^ i) - 1).Prime) :
    141108223 ≤ 3361 * (8191 * 2 ^ i) - 1 := by
  by_cases hi : 3 ≤ i
  · have hp2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    norm_num at hp2
    omega
  interval_cases i <;> norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] at hp

set_option maxHeartbeats 1500000 in
/-- In the 26407 branch all simple suppliers of 3361 have size at least 141108223. -/
theorem supplier_bound {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (hp : p ∈ P) (hdiv : 3361 ∣ p + 1) : 141108223 ≤ p := by
  have hz : Nat.Prime 41 := by norm_num
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := F1 13 (by decide) (by decide) (by decide) 3301 h3301 (by decide)
  have hcut := OMA.Erdos1052Z41Source3301.cutoff_of_26407
    hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407
  by_contra! hsmall
  obtain ⟨M, hM⟩ := hdiv
  have hM0 : M ≠ 0 := by rintro rfl; omega
  have hMeven : 2 ∣ M := by
    have hodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    have hmod : (p + 1) % 2 = 0 := by clear * - hodd; omega
    rw [hM, Nat.mul_mod, show 3361 % 2 = 1 by decide, one_mul, Nat.mod_mod] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  have hcofactor (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr41 : r ≠ 41) (hrM : r ∣ M) :
      r = 1303 ∨ r = 8191 := by
    have hrd : r ∣ p + 1 := by rw [hM]; exact hrM.mul_left _
    have h2r : 2 * r ∣ M :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm) hMeven hrM
    have hrsmall : r < 21000 := by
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
    · exact (h5no p hp hrd).elim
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
    · exact Or.inl rfl
    · rw [F3 3301 (by decide) (by decide) (by decide) p hp 26407 h26407 hrd (by decide)] at hM
      clear * - hM hM0
      omega
    · exact ((F6 3361 hr (by decide) (by decide) p hp) (hM.symm ▸ mul_dvd_mul_left 3361 hrM)).elim
    · exact Or.inr rfl
    · exact ((by decide : ¬ (26407 : ℕ) < 21000) hrsmall).elim
  by_cases hpure : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ M → r = 41
  · obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq hM0 hpure
    have hEq : p = 3361 * (2 ^ i * 41 ^ j) - 1 := by rw [← hform, ← hM, Nat.add_sub_cancel]
    exact (not_le_of_gt hsmall) (hEq ▸ pure_form_bound (hEq ▸ (hP p hp).1))
  push Not at hpure
  obtain ⟨r, hr, hr2, hrM, hr41⟩ := hpure
  have hchoice := hcofactor r hr hr2 hr41 hrM
  obtain ⟨T, hT⟩ := hrM
  have hT0 : T ≠ 0 := by rintro rfl; simp at hT; exact hM0 hT
  have hTsmall : T < 41 := by
    rw [hT] at hM
    rcases hchoice with rfl | rfl <;> clear * - hM hsmall <;> omega
  have hform : ∃ i, T = 2 ^ i := by
    apply two_pow_of_no_odd_prime
    intro t ht ht2 htT
    have htle := Nat.le_of_dvd (Nat.pos_of_ne_zero hT0) htT
    have htM : t ∣ M := by rw [hT]; exact htT.mul_left _
    rcases hcofactor t ht ht2 (by clear * - htle hTsmall; omega) htM with heq | heq <;> omega
  obtain ⟨i, hi⟩ := hform
  rw [hi] at hT
  rcases hchoice with rfl | rfl
  · have hEq : p = 3361 * (1303 * 2 ^ i) - 1 := by rw [← hT, ← hM, Nat.add_sub_cancel]
    exact (not_le_of_gt hsmall) (hEq ▸ mixed_1303_bound (hEq ▸ (hP p hp).1))
  · have hEq : p = 3361 * (8191 * 2 ^ i) - 1 := by rw [← hT, ← hM, Nat.add_sub_cancel]
    exact (not_le_of_gt hsmall) (hEq ▸ mixed_8191_bound (hEq ▸ (hP p hp).1))

/-- The 26407 branch forces a unique simple supplier of 3361 of at least 141108223. -/
theorem source_of_3361 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 3361 ∣ p + 1 ∧ 141108223 ≤ p := by
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hc := (hP 3361 h3361).1
  have hd : 3361 ∣ (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) h3361).mul_left _
  have hleft : ¬ 3361 ∣ (2 ^ m + 1) * (1 + 41 ^ e) := by
    rw [hc.dvd_mul]
    exact fun h => h.elim (no_binary_root hm4) (no_repeated_root hedvd)
  obtain ⟨p, hp, hdiv⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp ((hc.dvd_mul.mp hd).resolve_left hleft)
  exact ⟨p, ⟨hp, hdiv, supplier_bound hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407 hp hdiv⟩,
    fun q hq => F3 _ hc (by decide) (by decide) q hq.1 p hp hq.2.1 hdiv⟩

private theorem form_1303_bound {i j : ℕ} (hp : (1303 * (2 ^ i * 41 ^ j) - 1).Prime) :
    (1303 * (2 ^ i * 41 ^ j) - 1) = 166783 ∨ 13676287 ≤ (1303 * (2 ^ i * 41 ^ j) - 1) := by
  by_cases hj : j = 0
  · subst j
    by_cases hi : 14 ≤ i
    · right
      have hp2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hp2 ⊢
      omega
    interval_cases i <;> first | decide | norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] at hp
  by_cases hj : j = 1
  · subst j
    by_cases hi : 8 ≤ i
    · right
      have hp2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hp2 ⊢
      omega
    interval_cases i <;> first | decide | norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] at hp
  by_cases hj : j = 2
  · subst j
    by_cases hi : 3 ≤ i
    · right
      have hp2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hp2 ⊢
      omega
    interval_cases i <;> first | decide | norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] at hp
  right
  have h41 : (41 : ℕ) ^ 3 ≤ 41 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 1 ≤ (2 : ℕ) ^ i := pow_pos (by decide : 0 < (2 : ℕ)) i
  have hmul := Nat.mul_le_mul h2 h41
  norm_num at hmul
  omega

private theorem form_8191_bound {i j : ℕ} (hp : (8191 * (2 ^ i * 41 ^ j) - 1).Prime) :
    (8191 * (2 ^ i * 41 ^ j) - 1) = 16381 ∨ (8191 * (2 ^ i * 41 ^ j) - 1) = 262111 ∨ 1048447 ≤ (8191 * (2 ^ i * 41 ^ j) - 1) := by
  by_cases hj : j = 0
  · subst j
    by_cases hi : 7 ≤ i
    · right; right
      have hp2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hp2 ⊢
      omega
    interval_cases i <;> first | decide | norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] at hp
  by_cases hj : j = 1
  · subst j
    by_cases hi : 2 ≤ i
    · right; right
      have hp2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      norm_num at hp2 ⊢
      omega
    interval_cases i <;> first | decide | norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] at hp
  right; right
  have h41 : (41 : ℕ) ^ 2 ≤ 41 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 1 ≤ (2 : ℕ) ^ i := pow_pos (by decide : 0 < (2 : ℕ)) i
  have hmul := Nat.mul_le_mul h2 h41
  norm_num at hmul
  omega

private theorem small_cofactor {m e p q r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (hp : p ∈ P) (hq : q = 1303 ∨ q = 8191) (hd : q ∣ p + 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr41 : r ≠ 41) (hrd : r ∣ p + 1) (hsmall : r < 57830) :
    r = 1303 ∨ r = 3361 ∨ r = 8191 ∨ r = 26407 := by
  have hz : Nat.Prime 41 := by norm_num
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc d => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow d))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := F1 13 (by decide) (by decide) (by decide) 3301 h3301 (by decide)
  have hcut := OMA.Erdos1052Z41Source3301.cutoff_of_26407
    hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407
  have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
  have hrS : r ∈ ({3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 26407} : Finset ℕ) := by
    by_contra hn
    exact (not_le_of_gt hsmall) (hcut r hrP hn)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrS
  rcases hrS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h3src p hp hrd] at hd
    rcases hq with rfl | rfl <;> norm_num at hd
  · exact (h5no p hp hrd).elim
  · rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)] at hd
    rcases hq with rfl | rfl <;> norm_num at hd
  · rw [F3 13 (by decide) (by decide) (by decide) p hp 3301 h3301 hrd (by decide)] at hd
    rcases hq with rfl | rfl <;> norm_num at hd
  · rw [F3 127 (by decide) (by decide) (by decide) p hp 3301 h3301 hrd (by decide)] at hd
    rcases hq with rfl | rfl <;> norm_num at hd
  · rw [F3 163 (by decide) (by decide) (by decide) p hp 1303 h1303 hrd (by decide)] at hd
    rcases hq with rfl | rfl <;> norm_num at hd
  · exact Or.inl rfl
  · rw [F3 3301 (by decide) (by decide) (by decide) p hp 26407 h26407 hrd (by decide)] at hd
    rcases hq with rfl | rfl <;> norm_num at hd
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

set_option maxHeartbeats 800000 in
/-- The 26407 branch separates the two near suppliers of 1303 and 8191 from the far ones. -/
theorem other_supplier_bounds {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P) (hp : p ∈ P) :
    (1303 ∣ p + 1 → p = 166783 ∨ 13676287 ≤ p) ∧
    (8191 ∣ p + 1 → p = 262111 ∨ 1048447 ≤ p) := by
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc d => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow d))
  obtain ⟨_, _, _, _, _, F6, _, _⟩ := facts hP hK E
  have hcut := OMA.Erdos1052Z41Source3301.cutoff_of_26407
    hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407
  have hodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
  have hmod : (p + 1) % 2 = 0 := by clear * - hodd; omega
  have pure {q f : ℕ} (hq : q = 1303 ∨ q = 8191) (hf : (q = 1303 ∧ f = 13676287) ∨ (q = 8191 ∧ f = 1048447))
      (hd : q ∣ p + 1) (hs : p < f) : ∃ i j, p = q * (2 ^ i * 41 ^ j) - 1 := by
    obtain ⟨M, hM⟩ := hd
    have hM0 : M ≠ 0 := by rintro rfl; omega
    have hqmod : q % 2 = 1 := by rcases hq with rfl | rfl <;> decide
    have hMeven : 2 ∣ M := by
      have h := hmod
      rw [hM, Nat.mul_mod, hqmod, one_mul, Nat.mod_mod] at h
      exact Nat.dvd_of_mod_eq_zero h
    have hh : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ M → r = 41 := by
      intro r hr hr2 hrM
      by_contra hr41
      have hrd : r ∣ p + 1 := by rw [hM]; exact hrM.mul_left _
      have h2r : 2 * r ∣ M :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm) hMeven hrM
      have hrlo := Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) h2r
      have hrsm : r < 5250 := by
        rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hM hs hrlo <;> omega
      have hchoice := small_cofactor hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407
        hp hq (hM.symm ▸ dvd_mul_right q M) hr hr2 hr41 hrd (by clear * - hrsm; omega)
      rcases hchoice with rfl | rfl | rfl | rfl
      · rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (F6 1303 hr (by decide) (by decide) p hp) (hM.symm ▸ mul_dvd_mul_left 1303 hrM)
        · clear * - hM hs hrlo
          omega
      · have hfar := supplier_bound hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407 hp hrd
        rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hs hfar <;> omega
      · clear * - hrsm
        omega
      · clear * - hrsm
        omega
    obtain ⟨i, j, h⟩ := two_pow_mul_pow_of_odd_primes_eq hM0 hh
    exact ⟨i, j, by rw [← h, ← hM, Nat.add_sub_cancel]⟩
  constructor
  · intro hd
    by_cases hs : 13676287 ≤ p
    · exact Or.inr hs
    obtain ⟨i, j, hpEq⟩ := pure (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) hd (Nat.lt_of_not_ge hs)
    exact hpEq ▸ form_1303_bound (hpEq ▸ (hP p hp).1)
  · intro hd
    by_cases hs : 1048447 ≤ p
    · exact Or.inr hs
    obtain ⟨i, j, hpEq⟩ := pure (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) hd (Nat.lt_of_not_ge hs)
    have h : p = 16381 ∨ p = 262111 ∨ 1048447 ≤ p := hpEq ▸ form_8191_bound (hpEq ▸ (hP p hp).1)
    rcases h with rfl | h
    · exact ((by decide : ¬ 57830 ≤ (16381 : ℕ)) (hcut 16381 hp (by decide))).elim
    · exact h

/-- These three extra primes cannot coexist with 26407. -/
theorem no_131071_of_small_suppliers {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h262111 : 262111 ∈ P) : 131071 ∉ P := by
  have hz : Nat.Prime 41 := by norm_num
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  have h8191 := (OMA.Erdos1052Z41TwoAlternatives.requires_2131_or_8191
    hP hzP E hm4 hm he h127 h163 hn103).resolve_left hn2131
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := F1 13 (by decide) (by decide) (by decide) 3301 h3301 (by decide)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  let S : Finset ℕ := {3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 26407, 166783, 262111}
  have hS : S ⊆ P := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcap : (2 : ℚ) ≤ (1 + 1 / (133670 : ℚ)) * ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  have h := OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hcap
  exact fun hp => (by decide : ¬ 133670 < (131071 : ℕ)) (h _ hp (by decide))

set_option maxHeartbeats 1500000 in
/-- The source of 3361 and incompatible divisors, stated directly for n. -/
theorem source_3361_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n) :
    (∃! p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 41 ∧ 3361 ∣ p + 1 ∧ 141108223 ≤ p) ∧
    (166783 ∣ n → 262111 ∣ n → ¬ 131071 ∣ n) := by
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
      fun heq => hp41 (Finset.mem_singleton.mp heq)⟩
  have he2 : 2 ≤ n.factorization 41 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
  have hedvd : 32 ∣ n.factorization 41 := Nat.dvd_of_mod_eq_zero he
  have he32 := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) he2) hedvd
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127
  have h163 := mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163
  have hn103 : 103 ∉ P := fun h => hd103 (dvd_of_mem 103 h)
  have hn' : 2131 ∉ P := fun h => hn2131 (dvd_of_mem 2131 h)
  have h3361 := mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd3361
  have h3301 := mem_of_dvd 3301 (by norm_num) (by decide) (by decide) hd3301
  have h26407 := mem_of_dvd 26407 (by norm_num) (by decide) (by decide) hd26407
  obtain ⟨p, ⟨hp, hdiv, hmin⟩, huniq⟩ := source_of_3361 hP hzP E h4 (Nat.succ_le_of_lt ha)
    he32 hedvd h127 h163 hn103 hn' h3361 h3301 h26407
  refine ⟨⟨p, ⟨(hP p hp).1, dvd_of_mem p hp, (hP p hp).2, fun heq => hzP (heq ▸ hp), hdiv, hmin⟩, ?_⟩, ?_⟩
  · intro q hq
    exact huniq q ⟨mem_of_dvd q hq.1 hq.2.2.1 hq.2.2.2.1 hq.2.1, hq.2.2.2.2⟩
  · intro hd166783 hd262111 hd131071
    exact no_131071_of_small_suppliers hP hzP E h4 (Nat.succ_le_of_lt ha) he32 h127 h163 hn103 hn'
      h3361 h3301 h26407 (mem_of_dvd 166783 (by norm_num) (by decide) (by decide) hd166783)
      (mem_of_dvd 262111 (by norm_num) (by decide) (by decide) hd262111)
      (mem_of_dvd 131071 (by norm_num) (by decide) (by decide) hd131071)

#print axioms supplier_bound
#print axioms source_of_3361
#print axioms other_supplier_bounds
#print axioms no_131071_of_small_suppliers
#print axioms source_3361_of_large_h2

end OMA.Erdos1052Z41With26407
