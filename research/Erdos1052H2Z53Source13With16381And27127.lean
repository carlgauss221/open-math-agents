import Erdos1052H2Z53Without6781
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private not_prime_of_factor core_subset from Erdos1052H2Z53Without6781

private theorem source_13_below_570829_table {i j a b : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 15)
    (hj : j ≤ 2) (ha : a ≤ 1) (hb : b ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b < 43910)
    (hplo : 43783 ≤ 13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1)
    (hp : (13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1).Prime)
    (hn : 13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1 ≠ 43783) :
    13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1 = 176383 := by
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  all_goals norm_num at hplo
  all_goals norm_num at hn
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 199) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 83) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 23) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 17) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · rfl
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 23) (by decide) (by decide) (by decide) hp).elim

set_option maxHeartbeats 3500000 in
/-- With 16381 and 27127 present and 43783 absent, the only simple source of 13 below
570829 is 176383. -/
theorem supplier_13_eq_or_ge_570829_of_mem_16381_27127 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (h27127 : 27127 ∈ P) (hn43783 : 43783 ∉ P)
    (hp : p ∈ P) (hd : 13 ∣ p + 1) :
    p = 176383 ∨ 570829 ≤ p := by
  by_cases hlarge : 570829 ≤ p
  · exact Or.inr hlarge
  left
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he h127 h421 h h3391
  have hplo : 43783 ≤ p :=
    (supplier_13_eq_or_large hP hzP E hm4 hm he h127 h421 hp hd).resolve_left
      (fun eq => hn3301 (eq ▸ hp))
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 43910 := by clear * - hk hlarge; omega
  have hodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have htwo : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by
    have ho := Nat.odd_iff.mp hodd
    clear * - ho
    omega)
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  let T : Finset ℕ := {2, 53, 127, 421}
  let C := insert 16381 (insert 27127 core8191)
  have hC : C ⊆ P := Finset.insert_subset h16381
    (Finset.insert_subset h27127 (core_subset hP hzP E hm4 hm he h127 h421 h3391 h8191))
  have hcut (r : ℕ) (hrP : r ∈ P) (hnC : r ∉ C) : 21955 ≤ r := by
    exact Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num) E hC
      (by norm_num [C, core8191, Finset.prod_insert]) r hrP hnC)
  have hsub : k.primeFactors ⊆ T := by
    intro r hr
    by_contra hnT
    obtain ⟨hrPr, hrk, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := fun heq => hnT (by simp [T, heq])
    have hr53 : r ≠ 53 := fun heq => hnT (by simp [T, heq])
    have hr127 : r ≠ 127 := fun heq => hnT (by simp [T, heq])
    have hr421 : r ≠ 421 := fun heq => hnT (by simp [T, heq])
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 13
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ C := by
      by_contra hnCore
      have hbnd := hcut r hrP hnCore
      clear * - hbnd hlim hrSmall
      omega
    have hrCase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 211 ∨ r = 3391 ∨ r = 8191 ∨ r = 16381 := by
      simp only [C, core8191, Finset.mem_insert, Finset.mem_singleton] at hrCore
      clear * - hrCore hr127 hr421 hrSmall hlim
      omega
    rcases hrCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have heq := h3src p hp hrd
      clear * - heq hplo
      omega
    · exact h5no p hp hrd
    · have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
      clear * - heq hplo
      omega
    · exact F6 13 (by norm_num) (by decide) (by decide) p hp
        (hk.symm ▸ Nat.mul_dvd_mul_left 13 hrk)
    · have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hrd (by decide)
      clear * - heq hplo
      omega
    · have heq := F3 3391 (by norm_num) (by decide) (by decide) p hp 27127 h27127 hrd (by decide)
      exact (by decide : ¬ 13 ∣ (27127 : ℕ) + 1) (heq ▸ (show 13 ∣ p + 1 from ⟨k, hk⟩))
    · have heq := F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381 hrd (by decide)
      exact (by decide : ¬ 13 ∣ (16381 : ℕ) + 1) (heq ▸ (show 13 ∣ p + 1 from ⟨k, hk⟩))
    · obtain ⟨t, ht⟩ := h2r
      have ht1 : t = 1 := by clear * - ht hkpos hlim; omega
      have heq : p = 425905 := by clear * - ht ht1 hk; omega
      exact not_prime_of_factor (d := 5) (by decide) (by decide) (by decide)
        (heq ▸ (hP p hp).1)
  have hfacOne (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ≠ 53) :
      k.factorization q ≤ 1 := by
    by_contra! hbad
    have hpow := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 2 ≤ k.factorization q by omega)
    exact F6 q hq hq2 (Finset.notMem_singleton.mpr hq53) p hp
      (hk.symm ▸ (show q * q ∣ k from by simpa only [pow_two] using hpow).mul_left 13)
  have hi1 : 1 ≤ k.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hkpos)).mp hkEven
  have hi : k.factorization 2 ≤ 15 := by
    by_contra! hbad
    have hpow := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 16 ≤ k.factorization 2 by omega)
    exact (Nat.not_le.mpr hlim) ((by decide : 43910 ≤ 2 ^ 16).trans (Nat.le_of_dvd hkpos hpow))
  have hj : k.factorization 53 ≤ 2 := by
    by_contra! hbad
    have hpow := (hz.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 3 ≤ k.factorization 53 by omega)
    exact (Nat.not_le.mpr hlim) ((by decide : 43910 ≤ 53 ^ 3).trans (Nat.le_of_dvd hkpos hpow))
  have ha := hfacOne 127 (by norm_num) (by decide) (by decide)
  have hb := hfacOne 421 (by norm_num) (by decide) (by decide)
  have hform : k = 2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      127 ^ k.factorization 127 * 421 ^ k.factorization 421 := by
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
  have hpEq : p = 13 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      127 ^ k.factorization 127 * 421 ^ k.factorization 421) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPrime := (hP p hp).1
  rw [hform] at hlim
  have hn : p ≠ 43783 := fun heq => hn43783 (heq ▸ hp)
  rw [hpEq] at hpPrime hplo hn ⊢
  exact source_13_below_570829_table hi1 hi hj ha hb hlim hplo hpPrime hn

end OMA.Erdos1052Z53With421.Branch8191
