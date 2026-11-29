import Erdos1052H2Z53Source53887

namespace OMA.Erdos1052Z53With421.Branch6781.Source53887

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem no_other_small_supplier {i j a b : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 9)
    (hj : j ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b < 1024)
    (hne : 53887 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b) - 1 ≠ 107773)
    (hp : (53887 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b) - 1).Prime) : False := by
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  all_goals norm_num at hne
  all_goals norm_num at hp

set_option maxHeartbeats 2400000 in
/-- In the large 53887 branch, if 107773 is absent then the simple supplier
of 53887 is at least 55180287. -/
theorem supplier_53887_far_of_no_107773 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P)
    (h6781 : 6781 ∈ P) (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P)
    (hp : p ∈ P) (hd : 53887 ∣ p + 1) : 55180287 ≤ p := by
  by_contra! hnear
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 1024 := by clear * - hk hnear; omega
  have hodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have htwo : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by
    have ho := Nat.odd_iff.mp hodd
    clear * - ho
    omega)
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  let T : Finset ℕ := {2, 53, 13, 127}
  have hsub : k.primeFactors ⊆ T := by
    intro r hr
    by_contra hnT
    obtain ⟨hrPr, hrk, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := fun heq => hnT (by simp [T, heq])
    have hr53 : r ≠ 53 := fun heq => hnT (by simp [T, heq])
    have hr13 : r ≠ 13 := fun heq => hnT (by simp [T, heq])
    have hr127 : r ≠ 127 := fun heq => hnT (by simp [T, heq])
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 53887
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ core6781 := by
      by_contra hnCore
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 r hrP hnCore
      clear * - hcut hlim hrSmall
      omega
    have hrCase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 211 ∨ r = 421 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hrCore
      clear * - hrCore hr13 hr127 hrSmall hlim
      omega
    have hpBig : 53886 ≤ p := by clear * - hkpos hk; omega
    rcases hrCase with rfl | rfl | rfl | rfl | rfl
    · have heq := h3src p hp hrd
      clear * - heq hpBig
      omega
    · exact h5no p hp hrd
    · have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
      clear * - heq hpBig
      omega
    · have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hrd (by decide)
      clear * - heq hpBig
      omega
    · have heq := F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887 hrd (by decide)
      have hd' : 53887 ∣ p + 1 := ⟨k, hk⟩
      rw [heq] at hd'
      exact (by decide : ¬ 53887 ∣ (53887 : ℕ) + 1) hd'
  have hfacOne (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ≠ 53) :
      k.factorization q ≤ 1 := by
    by_contra! hbad
    have hpow := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 2 ≤ k.factorization q by omega)
    exact F6 q hq hq2 (Finset.notMem_singleton.mpr hq53) p hp
      (hk.symm ▸ (show q * q ∣ k from by simpa only [pow_two] using hpow).mul_left 53887)
  have hi1 : 1 ≤ k.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hkpos)).mp hkEven
  have hi : k.factorization 2 ≤ 9 := by
    by_contra! hbad
    have hpow := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 10 ≤ k.factorization 2 by omega)
    exact (Nat.not_le.mpr hlim) ((by decide : 1024 ≤ 2 ^ 10).trans (Nat.le_of_dvd hkpos hpow))
  have hj : k.factorization 53 ≤ 1 := by
    by_contra! hbad
    have hpow := (hz.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 2 ≤ k.factorization 53 by omega)
    exact (Nat.not_le.mpr hlim) ((by decide : 1024 ≤ 53 ^ 2).trans (Nat.le_of_dvd hkpos hpow))
  have ha := hfacOne 13 (by norm_num) (by decide) (by decide)
  have hb := hfacOne 127 (by norm_num) (by decide) (by decide)
  have hform : k = 2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      13 ^ k.factorization 13 * 127 ^ k.factorization 127 := by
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
  have hpEq : p = 53887 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      13 ^ k.factorization 13 * 127 ^ k.factorization 127) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPrime := (hP p hp).1
  have hpNe : p ≠ 107773 := fun eq => hn107773 (eq ▸ hp)
  rw [hpEq] at hpPrime hpNe
  rw [hform] at hlim
  exact no_other_small_supplier hi1 hi hj ha hb hlim hpNe hpPrime

theorem simple_supplier_of_53887_far {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e) (heven : e % 2 = 0)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P)
    (h6781 : 6781 ∈ P) (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) :
    ∃! p : ℕ, p ∈ P ∧ 53887 ∣ p + 1 ∧ 55180287 ≤ p := by
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := simple_supplier_of_53887 hP E heven h53887
  exact ⟨p, ⟨hp, hd, supplier_53887_far_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hp hd⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch6781.Source53887
