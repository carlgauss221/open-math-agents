import Erdos1052H2Z53Source430783With53887

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem no_prime_13_small_cofactor {i j : ℕ} (hi : i ≤ 14) (hj : j ≤ 2)
    (hlo : 350000 ≤ 13 * (2 ^ i * 53 ^ j) - 1) (hup : 2 ^ i * 53 ^ j < 30770)
    (hp : (13 * (2 ^ i * 53 ^ j) - 1).Prime) : False := by
  have hk : 26924 ≤ 2 ^ i * 53 ^ j := by omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · simp only [pow_zero, mul_one] at hk
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    change 2 ^ i ≤ 16384 at h
    omega
  · simp only [pow_one] at hk hup
    have hi9 : i = 9 := by
      by_contra hn
      rcases (show i ≤ 8 ∨ 10 ≤ i by omega) with hb | hb
      · have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hb
        change 2 ^ i ≤ 256 at h
        omega
      · have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hb
        change 1024 ≤ 2 ^ i at h
        omega
    subst i
    exact Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 352767)
      (by norm_num) (by norm_num) hp
  · change 26924 ≤ 2 ^ i * 2809 at hk
    change 2 ^ i * 2809 < 30770 at hup
    by_cases hb : i ≤ 3
    · have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hb
      change 2 ^ i ≤ 8 at h
      omega
    · have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 4 ≤ i by omega)
      change 16 ≤ 2 ^ i at h
      omega

/-- In this branch, a simple source of 13 below 400000 is 176383 or 352741. -/
theorem supplier_13_sharp_with_430783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (h216991 : 216991 ∈ P) (h430783 : 430783 ∈ P)
    (hp : p ∈ P) (hd : 13 ∣ p + 1) : p = 176383 ∨ p = 352741 ∨ 400000 ≤ p := by
  rcases Source53887.supplier_13_cutoff_with_53887 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hp hd with h | hlo
  · exact Or.inl h
  by_cases h352741 : p = 352741
  · exact Or.inr (Or.inl h352741)
  by_cases hfar : 400000 ≤ p
  · exact Or.inr (Or.inr hfar)
  exfalso
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 30770 := by clear * - hk hfar; omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 53 := by
    intro r hrPr hr2 hrk
    by_contra hr53
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 13
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ core6781 := by
      by_contra hnCore
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 r hrP hnCore
      clear * - hcut hlim hrSmall
      omega
    simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hrCore
    rcases hrCore with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := h3src p hp hrd
      clear * - h hlo
      omega
    · exact h5no p hp hrd
    · have h := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
      clear * - h hlo
      omega
    · exact F6 13 (by norm_num) (by decide) (by decide) p hp
        (hk.symm ▸ Nat.mul_dvd_mul_left 13 hrk)
    · have h := F3 127 (by norm_num) (by decide) (by decide) p hp 430783 h430783 hrd (by decide)
      clear * - h hfar
      omega
    · have h := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hrd (by decide)
      clear * - h hlo
      omega
    · have h := F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887 hrd (by decide)
      clear * - h hlo
      omega
    · have h := F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781 hrd (by decide)
      clear * - h hlo
      omega
    · have h := F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991 hrd (by decide)
      clear * - h hlo
      omega
    · obtain ⟨j, hj⟩ := h2r
      have hjpos : 0 < j := by
        apply Nat.pos_of_ne_zero
        intro h0
        rw [h0, Nat.mul_zero] at hj
        exact (Nat.ne_of_gt hkpos) hj
      have hjlt : j < 2 := by
        apply Nat.lt_of_mul_lt_mul_left (a := 2 * 13567)
        rw [← hj]
        exact hlim.trans_le (by norm_num)
      have hj1 : j = 1 := by clear * - hjpos hjlt; omega
      rw [hj1, Nat.mul_one] at hj
      exact h352741 (Nat.succ.inj (show p + 1 = 352742 by rw [hk, hj]))
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hle2 : 2 ^ i ≤ k := hform ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have hle53 : 53 ^ j ≤ k := hform ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have hi : i ≤ 14 := by
    by_contra! hi
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    exact (Nat.not_le.mpr hlim) ((by decide : 30770 ≤ 2 ^ 15).trans (h.trans hle2))
  have hj : j ≤ 2 := by
    by_contra! hj
    have h := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj
    exact (Nat.not_le.mpr hlim) ((by decide : 30770 ≤ 53 ^ 3).trans (h.trans hle53))
  have hpEq : p = 13 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  have hPr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hlo hPr
  exact no_prime_13_small_cofactor hi hj hlo hlim hPr

private theorem small_352741_cofactor_is_composite {j : ℕ} (hpos : 1 ≤ j) (hlt : j < 10) :
    ¬ (705482 * j - 1).Prime := by
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : (7 : ℕ) ∣ 705482 * 1 - 1)
      (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 705482 * 2 - 1)
      (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : (5 : ℕ) ∣ 705482 * 3 - 1)
      (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : (47 : ℕ) ∣ 705482 * 4 - 1)
      (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 705482 * 5 - 1)
      (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : (13 : ℕ) ∣ 705482 * 6 - 1)
      (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : (11 : ℕ) ∣ 705482 * 7 - 1)
      (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : (3 : ℕ) ∣ 705482 * 8 - 1)
      (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : (43 : ℕ) ∣ 705482 * 9 - 1)
      (by norm_num) (by norm_num)

/-- Every odd prime supplying 352741 is at least 7054819. -/
theorem supplier_352741_arithmetic_lower {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 352741 ∣ p + 1) : 7054819 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hk0
    rw [hk0, Nat.mul_zero] at hk
    exact Nat.succ_ne_zero p hk
  have hlim : k < 20 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 352741)
    rw [← hk]
    change p + 1 < 7054820
    exact Nat.succ_lt_succ hsmall
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  obtain ⟨j, hj⟩ := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left
    (by norm_num)
  have hjlo : 1 ≤ j := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, Nat.mul_zero] at hj
    exact Nat.ne_of_gt hkpos hj
  have hjlt : j < 10 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2)
    rw [← hj]
    exact hlim
  have hsum : p + 1 = 705482 * j := by rw [hk, hj, ← Nat.mul_assoc]
  have hpEq : p = 705482 * j - 1 := by rw [← hsum, Nat.add_sub_cancel]
  exact small_352741_cofactor_is_composite hjlo hjlt (hpEq ▸ hp)

end OMA.Erdos1052Z53With421.Branch6781
