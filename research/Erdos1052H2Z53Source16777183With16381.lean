import Erdos1052H2Z53Required16777183
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421.Branch6781.Source53887 (supply_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

open private not_dvd_even_pow_add_one_of_three_mod_four from Erdos1052H2Z53MersenneSuppliersWith16381

private theorem small_16777183_cofactors {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2)
    (hlim : 2 ^ i * 53 ^ j < 13568)
    (hp : (16777183 * (2 ^ i * 53 ^ j) - 1).Prime) :
    16777183 * (2 ^ i * 53 ^ j) - 1 = 14227051183 := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 33773) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim

/-- The only simple source of 16777183 below 227632818943 is 14227051183. -/
theorem supplier_16777183_cases_with_16381 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (h176383 : 176383 ∈ P) (h430783 : 430783 ∈ P) (hp : p ∈ P) (hd : 16777183 ∣ p + 1) :
    p = 14227051183 ∨ 227632818943 ≤ p := by
  by_cases hfar : 227632818943 ≤ p
  · exact Or.inr hfar
  left
  have he4 : 4 ≤ e := (by decide : 4 ≤ 5).trans he
  have hcut := additional_prime_ge_8035389_with_16777183 hP hzP E hm4 hm he
    h127 h421 h3391 h8191 h16381 hn13567 hn43783 h176383 h430783
  have hlo := hcut p hp
    (fun hc => (by decide : ∀ q ∈ coreWith16777183, ¬ 16777183 ∣ q + 1) p hc hd)
  have h27127 := mem_27127_of_mem_16381 hP hzP E hm4 hm he4
    h127 h421 h3391 h8191 h16381 hn13567
  have h53887 := mem_53887_of_mem_8191_16381_without_13567_43783 hP hzP E hm4 hm he4
    h127 h421 h3391 h8191 h16381 hn13567 hn43783
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 13568 := by clear * - hk hfar; omega
  have hpOdd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hpOdd; omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by clear * - he; omega)
  have hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 53 := by
    intro r hrPr hr2 hrk
    by_contra hr53
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 16777183
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrC : r ∈ coreWith16777183 := by
      by_contra hnC
      have hfar := hcut r hrP hnC
      clear * - hfar hrSmall hlim
      omega
    have hrCases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 127 ∨ r = 211 ∨ r = 421 ∨ r = 3391 := by
      simp only [coreWith16777183, coreWith107773And131071, core8191, Finset.mem_insert, Finset.mem_singleton] at hrC
      clear * - hrC hrSmall hlim
      omega
    have known_supplier {s : ℕ} (hs : s ∈ P) (hsd : r ∣ s + 1) (hsSmall : s < 8035389) :
        False := by
      have heq := F3 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp s hs hrd hsd
      clear * - heq hlo hsSmall
      omega
    rcases hrCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi0 : 1 ≤ i := by
    by_contra! hi
    rw [hform, Nat.lt_one_iff.mp hi, pow_zero, one_mul] at hkEven
    exact (by decide : ¬ 2 ∣ (53 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow hkEven)
  have hi : i ≤ 13 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    have hle : 2 ^ 14 ≤ k := hform ▸ hpow.trans (Nat.le_mul_of_pos_right _ (by positivity))
    exact (Nat.not_le.mpr hlim) ((by decide : 13568 ≤ 2 ^ 14).trans hle)
  have hj : j ≤ 2 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj
    have hle : 53 ^ 3 ≤ k := hform ▸ hpow.trans (Nat.le_mul_of_pos_left _ (by positivity))
    exact (Nat.not_le.mpr hlim) ((by decide : 13568 ≤ 53 ^ 3).trans hle)
  have hpEq : p = 16777183 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPrime := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPrime ⊢
  exact small_16777183_cofactors hi0 hi hj hlim hpPrime

/-- When e is even, the forced source of 524287 itself has a unique simple source. -/
theorem simple_supplier_of_16777183_with_16381 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (he2 : e % 2 = 0)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (h176383 : 176383 ∈ P) (h430783 : 430783 ∈ P) :
    ∃! p, p ∈ P ∧ 16777183 ∣ p + 1 ∧ (p = 14227051183 ∨ 227632818943 ≤ p) := by
  have h16777183 := mem_16777183_with_16381_176383_430783 hP hzP E hm4 hm he
    h127 h421 h3391 h8191 h16381 hn13567 hn43783 h176383 h430783
  have hq := (hP 16777183 h16777183).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := supply_of_balance hP E h16777183 (by decide)
    (not_dvd_even_pow_add_one_of_three_mod_four hq (by decide) (by omega))
    (not_dvd_even_pow_add_one_of_three_mod_four hq (by decide) he2)
  exact ⟨p, ⟨hp, hd, supplier_16777183_cases_with_16381 hP hzP E hm4 hm he
    h127 h421 h3391 h8191 h16381 hn13567 hn43783 h176383 h430783 hp hd⟩,
    fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

/-- The saturated branch requires 92045311 or 152450047. -/
theorem mem_92045311_or_152450047_with_16381_176383_430783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h16381P : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (h176383 : 176383 ∈ P) (h430783 : 430783 ∈ P) :
    92045311 ∈ P ∨ 152450047 ∈ P := by
  apply mem_92045311_or_152450047_of_16777183_supplier_bound hP hzP E hm4 hm he
    h127P h421P h3391P h8191P h16381P hn13567 hn43783 h176383 h430783
  intro p hp hd
  rcases supplier_16777183_cases_with_16381 hP hzP E hm4 hm he
    h127P h421P h3391P h8191P h16381P hn13567 hn43783 h176383 h430783 hp hd with rfl | hfar
  · exact le_rfl
  · exact (by decide : 14227051183 ≤ 227632818943).trans hfar

end OMA.Erdos1052Z53With421.Branch8191
