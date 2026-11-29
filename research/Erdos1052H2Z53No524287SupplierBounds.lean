import Erdos1052H2Z53Required107773With16381

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private def coreWithout524287 : Finset ℕ :=
  insert 1438207 (insert 430783 (insert 176383 coreWith107773And131071))

private theorem targets_have_no_source_in_core {q : ℕ}
    (h : q = 27127 ∨ q = 430783 ∨ q = 131071) :
    ∀ p ∈ coreWithout524287, ¬ q ∣ p + 1 := by
  rcases h with rfl | rfl | rfl <;> decide

private theorem supplier_27127_cofactor_table {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 14) (hj : j ≤ 2)
    (hlim : 2 ^ i * 53 ^ j < 32762) (hp : (27127 * (2 ^ i * 53 ^ j) - 1).Prime) :
    False := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  · exact Nat.not_prime_of_dvd_of_lt (m := 227) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 463) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 47) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 31) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 179) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp

private theorem supplier_430783_cofactor_table {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 14) (hj : j ≤ 2)
    (hlim : 2 ^ i * 53 ^ j < 2048) (hp : (430783 * (2 ^ i * 53 ^ j) - 1).Prime) :
    False := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 211) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp

private theorem supplier_131071_cofactor_table {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 14) (hj : j ≤ 2)
    (hlim : 2 ^ i * 53 ^ j < 512) (hp : (131071 * (2 ^ i * 53 ^ j) - 1).Prime) :
    131071 * (2 ^ i * 53 ^ j) - 1 = 4194271 := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 409) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 71) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim

/-- The core without 524287 improves the valuation bound and three supplier bounds. -/
theorem supplier_bounds_with_16381_without_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (hn524287 : 524287 ∉ P) :
    34 ≤ m ∧
    (∀ p ∈ P, 27127 ∣ p + 1 → 888734773 ≤ p) ∧
    (∀ p ∈ P, 430783 ∣ p + 1 → 882243583 ≤ p) ∧
    (∀ p ∈ P, 131071 ∣ p + 1 → p = 4194271 ∨ 67108351 ≤ p) := by
  have he4 : 4 ≤ e := (by decide : 4 ≤ 5).trans he
  obtain ⟨h176383, h430783, h1438207, h3⟩ := mem_176383_430783_1438207_with_16381_of_no_524287
    hP hzP E hm4 hm he h127 h421 h3391 h8191 h16381 hn13567 hn43783 hn524287
  have hcut : ∀ p ∈ P, p ∉ coreWithout524287 → 716284 ≤ p :=
    (additional_prime_cutoffs_with_16381_176383_430783 hP hzP E hm4 hm he4
      h127 h421 h3391 h8191 h16381 hn13567 hn43783 h176383 h430783).2 h1438207
  have h27127 := mem_27127_of_mem_16381 hP hzP E hm4 hm he4 h127 h421 h3391 h8191 h16381 hn13567
  have h53887 := mem_53887_of_mem_8191_16381_without_13567_43783 hP hzP E hm4 hm he4
    h127 h421 h3391 h8191 h16381 hn13567 hn43783
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, F2, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by clear * - he; omega)
  have small_cofactor_form {p q k : ℕ} (hp : p ∈ P)
      (hq : q = 27127 ∨ q = 430783 ∨ q = 131071)
      (hk : p + 1 = q * k) (hlim : k < 32762) :
      ∃ i j, 1 ≤ i ∧ i ≤ 14 ∧ j ≤ 2 ∧ k = 2 ^ i * 53 ^ j := by
    have hlo := hcut p hp
      (fun hc => targets_have_no_source_in_core hq p hc ⟨k, hk⟩)
    have hkpos : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, Nat.mul_zero] at hk
      exact Nat.succ_ne_zero p hk
    have hq2 : ¬ 2 ∣ q := by rcases hq with rfl | rfl | rfl <;> decide
    have hpOdd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
    have htwo : 2 ∣ p + 1 := by clear * - hpOdd; omega
    have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left hq2
    have hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 53 := by
      intro r hrPr hr2 hrk
      by_contra hr53
      have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left q
      have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
      have hrSmall := Nat.le_of_dvd hkpos h2r
      have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
      have hrC : r ∈ coreWithout524287 := by
        by_contra hnC
        have hfar := hcut r hrP hnC
        clear * - hfar hrSmall hlim
        omega
      have hrCases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 127 ∨ r = 211 ∨ r = 421 ∨
          r = 3391 ∨ r = 8191 := by
        simp only [coreWithout524287, coreWith107773And131071, core8191,
          Finset.mem_insert, Finset.mem_singleton] at hrC
        clear * - hrC hrSmall hlim
        omega
      have known_supplier {s : ℕ} (hs : s ∈ P) (hsd : r ∣ s + 1) (hsSmall : s < 716284) :
          False := by
        have heq := F3 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp s hs hrd hsd
        clear * - heq hlo hsSmall
        omega
      rcases hrCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have heq := h3src p hp hrd
        clear * - heq hlo
        omega
      · exact h5no p hp hrd
      · exact known_supplier h13 (by decide) (by decide)
      · exact known_supplier h176383 (by decide) (by decide)
      · exact known_supplier h430783 (by decide) (by decide)
      · exact known_supplier h421 (by decide) (by decide)
      · exact known_supplier h53887 (by decide) (by decide)
      · exact known_supplier h27127 (by decide) (by decide)
      · exact known_supplier h16381 (by decide) (by decide)
    obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
    have hi0 : 1 ≤ i := by
      by_contra! hi
      rw [hform, Nat.lt_one_iff.mp hi, pow_zero, one_mul] at hkEven
      exact (by decide : ¬ 2 ∣ (53 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow hkEven)
    have hi : i ≤ 14 := by
      by_contra! hi
      have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      have hle : 2 ^ 15 ≤ k := hform ▸ hpow.trans (Nat.le_mul_of_pos_right _ (by positivity))
      exact (Nat.not_le.mpr hlim) ((by decide : 32762 ≤ 2 ^ 15).trans hle)
    have hj : j ≤ 2 := by
      by_contra! hj
      have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj
      have hle : 53 ^ 3 ≤ k := hform ▸ hpow.trans (Nat.le_mul_of_pos_left _ (by positivity))
      exact (Nat.not_le.mpr hlim) ((by decide : 32762 ≤ 53 ^ 3).trans hle)
    exact ⟨i, j, hi0, hi, hj, hform⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! hsmall
    have hmCases : m = 22 ∨ m = 26 ∨ m = 30 := by clear * - hm hm4 hsmall; omega
    rcases hmCases with rfl | rfl | rfl
    · have h397 := F2 397 (by norm_num) (by decide) (by decide) (by decide)
      exact (by decide : ¬ 716284 ≤ 397) (hcut 397 h397 (by decide))
    · have h157 := F2 157 (by norm_num) (by decide) (by decide) (by decide)
      exact (by decide : ¬ 716284 ≤ 157) (hcut 157 h157 (by decide))
    · exact h3 (by decide)
  · intro p hp hd
    by_contra! hsmall
    obtain ⟨k, hk⟩ := hd
    have hlim : k < 32762 := by clear * - hk hsmall; omega
    obtain ⟨i, j, hi0, hi, hj, hform⟩ := small_cofactor_form hp (Or.inl rfl) hk hlim
    have hPEq : p = 27127 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
    exact supplier_27127_cofactor_table hi0 hi hj (hform ▸ hlim) (hPEq ▸ (hP p hp).1)
  · intro p hp hd
    by_contra! hsmall
    obtain ⟨k, hk⟩ := hd
    have hlim : k < 2048 := by clear * - hk hsmall; omega
    obtain ⟨i, j, hi0, hi, hj, hform⟩ := small_cofactor_form hp (Or.inr (Or.inl rfl)) hk
      (hlim.trans (by decide : 2048 < 32762))
    have hPEq : p = 430783 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
    exact supplier_430783_cofactor_table hi0 hi hj (hform ▸ hlim) (hPEq ▸ (hP p hp).1)
  · intro p hp hd
    by_cases hfar : 67108351 ≤ p
    · exact Or.inr hfar
    left
    obtain ⟨k, hk⟩ := hd
    have hlim : k < 512 := by clear * - hk hfar; omega
    obtain ⟨i, j, hi0, hi, hj, hform⟩ := small_cofactor_form hp (Or.inr (Or.inr rfl)) hk
      (hlim.trans (by decide : 512 < 32762))
    have hPEq : p = 131071 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
    rw [hPEq]
    exact supplier_131071_cofactor_table hi0 hi hj (hform ▸ hlim) (hPEq ▸ (hP p hp).1)

/-- An odd prime supplying 4194271 is at least 33554167. -/
theorem supplier_4194271_arithmetic_lower {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 4194271 ∣ p + 1) : 33554167 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 8 := by clear * - hk hsmall; omega
  have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have htwo : 2 ∣ p + 1 := by clear * - hpOdd; omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hcases : k = 2 ∨ k = 4 ∨ k = 6 := by clear * - hkpos hlim hkEven; omega
  have hPEq : p = 4194271 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  rw [hPEq] at hp
  rcases hcases with rfl | rfl | rfl
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp

end OMA.Erdos1052Z53With421.Branch8191
