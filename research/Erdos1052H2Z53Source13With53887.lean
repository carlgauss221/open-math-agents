import Erdos1052H2Z53Source53887

namespace OMA.Erdos1052Z53With421.Branch6781.Source53887

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem source_13_through_350000_table {i j a b : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 14) (hj : j ≤ 2)
    (ha : a ≤ 1) (hb : b ≤ 1) (hlim : 2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b < 26924)
    (hplo : 43783 ≤ 13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1)
    (hp : (13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1).Prime) :
    13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1 = 43783 ∨
      13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1 = 176383 := by
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  all_goals norm_num at hplo
  all_goals norm_num at hp
  all_goals decide


set_option maxHeartbeats 2600000 in
/-- In the 6781 branch, a simple source of 13 is 43783, 176383, or at least 350000. -/
theorem supplier_13_through_350000_of_mem_6781 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (hp : p ∈ P) (hd : 13 ∣ p + 1) : p = 43783 ∨ p = 176383 ∨ 350000 ≤ p := by
  by_cases hlarge : 350000 ≤ p
  · exact Or.inr (Or.inr hlarge)
  have he3 : 3 ≤ e := by omega
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he3 h127 h421 h h3391
  have hplo : 43783 ≤ p :=
    (supplier_13_eq_or_large hP hzP E hm4 hm he3 h127 h421 hp hd).resolve_left
      (fun eq => hn3301 (eq ▸ hp))
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 26924 := by clear * - hk hlarge; omega
  have hodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have htwo : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by
    have ho := Nat.odd_iff.mp hodd
    clear * - ho
    omega)
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  let T : Finset ℕ := {2, 53, 127, 421}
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
    have hrCore : r ∈ core6781 := by
      by_contra hnCore
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 r hrP hnCore
      clear * - hcut hlim hrSmall
      omega
    have hrCase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 211 ∨ r = 3391 ∨ r = 6781 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hrCore
      clear * - hrCore hr127 hr421 hrSmall hlim
      omega
    rcases hrCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have heq := h3src p hp hrd
      clear * - heq hplo
      omega
    · exact h5no p hp hrd
    · have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
      clear * - heq hplo
      omega
    · exact F6 13 (by norm_num) (by decide) (by decide) p hp (hk.symm ▸ Nat.mul_dvd_mul_left 13 hrk)
    · have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hrd (by decide)
      clear * - heq hplo
      omega
    · have heq := F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781 hrd (by decide)
      have hbad : ¬ 13 ∣ 6781 + 1 := by decide
      exact hbad (heq ▸ (show 13 ∣ p + 1 from ⟨k, hk⟩))
    · obtain ⟨l, hl⟩ := h2r
      have hl1 : l = 1 := by
        have hmul : (2 * 6781) * l < (2 * 6781) * 2 := by
          rw [← hl]
          exact hlim.trans_le (by decide)
        have hlt := Nat.lt_of_mul_lt_mul_left hmul
        have hl0 : l ≠ 0 := by
          intro hzero
          simp [hzero] at hl
          exact (Nat.ne_of_gt hkpos) hl
        clear * - hl0 hlt
        omega
      have hkEq : k = 13562 := by simpa [hl1] using hl
      have hpEq : p = 176305 := by clear * - hk hkEq; omega
      exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 176305) (by decide) (by decide))
        (hpEq ▸ (hP p hp).1)
  have hfacOne (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ≠ 53) :
      k.factorization q ≤ 1 := by
    by_contra! hbad
    have hpow := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 2 ≤ k.factorization q by omega)
    exact F6 q hq hq2 (Finset.notMem_singleton.mpr hq53) p hp
      (hk.symm ▸ (show q * q ∣ k from by simpa only [pow_two] using hpow).mul_left 13)
  have hi1 : 1 ≤ k.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hkpos)).mp hkEven
  have hi : k.factorization 2 ≤ 14 := by
    by_contra! hbad
    have hpow := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 15 ≤ k.factorization 2 by omega)
    exact (Nat.not_le.mpr hlim) ((by decide : 26924 ≤ 2 ^ 15).trans (Nat.le_of_dvd hkpos hpow))
  have hj : k.factorization 53 ≤ 2 := by
    by_contra! hbad
    have hpow := (hz.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 3 ≤ k.factorization 53 by omega)
    exact (Nat.not_le.mpr hlim) ((by decide : 26924 ≤ 53 ^ 3).trans (Nat.le_of_dvd hkpos hpow))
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
  rw [hpEq] at hpPrime hplo ⊢
  exact (source_13_through_350000_table hi1 hi hj ha hb hlim hplo hpPrime).elim Or.inl (fun eq => Or.inr (Or.inl eq))


/-- In the 53887 branch, a source of 13 is 176383 or at least 350000. -/
theorem supplier_13_cutoff_with_53887 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P)
    (h6781 : 6781 ∈ P) (h53887 : 53887 ∈ P)
    (hp : p ∈ P) (hd : 13 ∣ p + 1) : p = 176383 ∨ 350000 ≤ p := by
  rcases supplier_13_through_350000_of_mem_6781 hP hzP E hm4 hm he h127 h421 h3391 h6781 hp hd with
    h | h | h
  · subst p
    have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
      fun c hc hd => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    exact ((by decide : ¬ (43783 : ℕ) = 53887)
      (F3 421 (by norm_num) (by decide) (by decide) 43783 hp 53887 h53887
        (by decide) (by decide))).elim
  · exact Or.inl h
  · exact Or.inr h

/-- The forced successors in the 53887 branch give m ≥ 42. -/
theorem exponent_ge_42_of_mem_53887 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P)
    (h6781 : 6781 ∈ P) (h53887 : 53887 ∈ P) : 42 ≤ m := by
  let S := insert 53887 core6781
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h211 := F1 211 (by norm_num) (by decide) (by decide) 421 h421 (by decide)
  have h13567 := mem_13567_of_mem_6781 hP hzP E hm4 hm he h127 h421 h3391 h6781
  have hcore : core6781 ⊆ P := by
    intro p hp
    simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hS : S ⊆ P := Finset.insert_subset h53887 hcore
  have hdivS : 2 ^ 39 ∣ ∏ p ∈ S, (p + 1) := by
    norm_num [S, core6781, Finset.prod_insert, Finset.prod_singleton]
  have hdivP := hdivS.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
  have h53even : 2 ∣ 1 + 53 ^ e := by
    have h53odd : Odd (53 ^ e) := (show Odd (53 : ℕ) by decide).pow
    obtain ⟨k, hk⟩ := h53odd
    exact ⟨k + 1, by omega⟩
  have hdiv : 2 ^ (39 + 1) ∣ 2 ^ (m + 1) * (53 ^ e * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E, mul_assoc, pow_succ, mul_comm (2 ^ 39) 2]
    exact (mul_dvd_mul h53even hdivP).mul_left _
  have hno_two : ¬ 2 ∣ 53 ^ e * ∏ p ∈ P, p := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 2 ∣ (53 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
    · obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
      exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hdp).symm
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hno_two).pow_left (39 + 1)
  have hpower : 2 ^ (39 + 1) ∣ 2 ^ (m + 1) := hcop.dvd_of_dvd_mul_right hdiv
  have h := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hpower
  omega

end OMA.Erdos1052Z53With421.Branch6781.Source53887
