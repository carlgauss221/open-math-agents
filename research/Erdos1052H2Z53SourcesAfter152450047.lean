import Erdos1052H2Z53Source33554167
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private core_subset from Erdos1052H2Z53After4194271
open private initialCore extendedCore extended_core_upper from Erdos1052H2Z53After46019263
open private assigned_sources_below108544 from Erdos1052H2Z53Source33554167

private theorem small_supplier_cofactor_cases {m e p c k : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r)
    (hp : p ∈ P) (hc : 33554167 ≤ c) (hc2 : ¬ 2 ∣ c)
    (hk : p + 1 = c * k) (hklim : k < 217088) :
    k = 107774 ∨ k = 215548 ∨
      ∃ i : Fin 18, ∃ j : Fin 3, 0 < (i : ℕ) ∧ k = 2 ^ (i : ℕ) * 53 ^ (j : ℕ) := by
  have hkpos : 0 < k := by
    by_contra! h
    have hz : k = 0 := Nat.eq_zero_of_le_zero h
    rw [hz] at hk
    simp at hk
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left hc2
  by_cases hshared : 53887 ∣ k
  · obtain ⟨d, hd⟩ := (show Nat.Coprime 2 53887 by decide).mul_dvd_of_dvd_of_dvd hkEven hshared
    have hCases : d = 1 ∨ d = 2 := by
      change k = 107774 * d at hd
      clear * - hd hkpos hklim
      omega
    rcases hCases with rfl | rfl
    · exact Or.inl hd
    · exact Or.inr (Or.inl hd)
  have hpBig : 46019263 < p := by
    have hkle := Nat.le_of_dvd hkpos hkEven
    have hprod : 33554167 * 2 ≤ c * k := Nat.mul_le_mul hc hkle
    rw [← hk] at hprod
    clear * - hprod
    omega
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨s, hs, _, rfl, _⟩ := second_additional_simple_prime_eq_33554167_after_16777183
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183
  have hCore : extendedCore ⊆ P :=
    Finset.insert_subset h46019263 (Finset.insert_subset hs (Finset.insert_subset h16777183
      (core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573)))
  have hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 53 := by
    intro r hr hr2 hrdk
    by_contra hr53
    have hrd : r ∣ p + 1 := hk.symm ▸ hrdk.mul_left c
    have h2r := (hr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrdk
    have hrBound := Nat.le_of_dvd hkpos h2r
    have hrSmall : r < 108544 := by clear * - hrBound hklim; omega
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ extendedCore := by
      suffices hrInitial : r ∈ initialCore from Finset.mem_insert_of_mem hrInitial
      by_contra hnot
      have hb := hmin r hrP hnot
      clear * - hb hrSmall
      omega
    rcases assigned_sources_below108544 r hrCore hrSmall with rfl | rfl | ⟨t, ht, htd⟩
    · exact h5no p hp hrd
    · exact hshared hrdk
    · have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp t (hCore ht) hrd htd
      exact (not_le_of_gt hpBig) (heq.symm ▸ extended_core_upper t ht)
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi0 : 0 < i := by
    by_contra! hn
    have hiZero := Nat.eq_zero_of_le_zero hn
    rw [hform, hiZero, pow_zero, one_mul] at hkEven
    exact (by decide : ¬ (2 : ℕ) ∣ 53) (Nat.prime_two.dvd_of_dvd_pow hkEven)
  have hi : i < 18 := by
    by_contra! hn
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
    have hle := Nat.le_mul_of_pos_right (2 ^ i) (by positivity : 0 < 53 ^ j)
    exact (not_le_of_gt hklim) ((by decide : 217088 ≤ 2 ^ 18).trans (hpow.trans (hform ▸ hle)))
  have hj : j < 3 := by
    by_contra! hn
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hn
    have hi2 : 2 ≤ 2 ^ i := Nat.le_self_pow (Nat.ne_of_gt hi0) 2
    have h2le : 2 * 53 ^ 3 ≤ 2 ^ i * 53 ^ j := Nat.mul_le_mul hi2 hpow
    exact (not_le_of_gt hklim) ((by decide : 217088 ≤ 2 * 53 ^ 3).trans (hform ▸ h2le))
  exact Or.inr (Or.inr ⟨⟨i, hi⟩, ⟨j, hj⟩, hi0, hform⟩)

private def divisorTable252495391 : Fin 3 → Array ℕ := ![
  #[0, 2053, 3, 7, 3, 16673, 3, 0, 3, 7, 3, 2969, 3, 56101, 3, 7, 3, 19],
  #[0, 3, 2267, 3, 7, 3, 19, 3, 23, 3, 7, 3],
  #[0, 29, 3, 13, 3, 7, 3]]

private theorem checked_successor252495391 (j : Fin 3) : ∀ i : Fin 18,
    0 < (i : ℕ) → 2 ^ (i : ℕ) * 53 ^ (j : ℕ) < 217088 →
    (i : ℕ) ≠ 7 ∨ (j : ℕ) ≠ 0 →
    let p := 252495391 * (2 ^ (i : ℕ) * 53 ^ (j : ℕ)) - 1
    let d := (divisorTable252495391 j).getD i 0
    1 < d ∧ d < p ∧ d ∣ p := by
  fin_cases j <;> decide +kernel

/-- A simple successor supplying 252495391 is 32319410047 or at least 54813719441407. -/
theorem supplier_252495391_cases_after_46019263 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r)
    (hp : p ∈ P) (hd : 252495391 ∣ p + 1) : p = 32319410047 ∨ 54813719441407 ≤ p := by
  by_cases hfar : 54813719441407 ≤ p
  · exact Or.inr hfar
  obtain ⟨k, hk⟩ := hd
  have hklim : k < 217088 := by clear * - hk hfar; omega
  rcases small_supplier_cofactor_cases hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp
      (by decide) (by decide) hk hklim with rfl | rfl | ⟨i, j, hi0, hform⟩
  · have heq : p = 27212438269633 := by clear * - hk; omega
    exact (Nat.not_prime_of_dvd_of_lt (by decide : 31 ∣ 27212438269633)
      (by decide) (by decide) (heq ▸ (hP p hp).1)).elim
  · have heq : p = 54424876539267 := by clear * - hk; omega
    exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 54424876539267)
      (by decide) (by decide) (heq ▸ (hP p hp).1)).elim
  by_cases hs : (i : ℕ) = 7 ∧ (j : ℕ) = 0
  · have hkEq : k = 128 := by
      rw [hform, hs.1, hs.2]
      decide
    exact Or.inl (by clear * - hk hkEq; omega)
  have hCheck := checked_successor252495391 j i hi0 (hform ▸ hklim) (not_and_or.mp hs)
  have hpEq : p = 252495391 * (2 ^ (i : ℕ) * 53 ^ (j : ℕ)) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  exact (Nat.not_prime_of_dvd_of_lt hCheck.2.2 hCheck.1 hCheck.2.1 (hpEq ▸ (hP p hp).1)).elim

private def divisorTable1073733343 : Fin 3 → Array ℕ := ![
  #[0, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 0, 3, 5],
  #[0, 3, 5, 3, 11, 3, 5, 3, 7, 3, 5, 3],
  #[0, 13, 3, 5, 3, 1297, 3]]

private theorem checked_successor1073733343 (j : Fin 3) : ∀ i : Fin 18,
    0 < (i : ℕ) → 2 ^ (i : ℕ) * 53 ^ (j : ℕ) < 217088 →
    (i : ℕ) ≠ 15 ∨ (j : ℕ) ≠ 0 →
    let p := 1073733343 * (2 ^ (i : ℕ) * 53 ^ (j : ℕ)) - 1
    let d := (divisorTable1073733343 j).getD i 0
    1 < d ∧ d < p ∧ d ∣ p := by
  fin_cases j <;> decide +kernel

/-- A simple successor supplying 1073733343 is 35184094183423 or at least 233094623965183. -/
theorem supplier_1073733343_cases_after_46019263 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r)
    (hp : p ∈ P) (hd : 1073733343 ∣ p + 1) : p = 35184094183423 ∨ 233094623965183 ≤ p := by
  by_cases hfar : 233094623965183 ≤ p
  · exact Or.inr hfar
  obtain ⟨k, hk⟩ := hd
  have hklim : k < 217088 := by clear * - hk hfar; omega
  rcases small_supplier_cofactor_cases hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin hp
      (by decide) (by decide) hk hklim with rfl | rfl | ⟨i, j, hi0, hform⟩
  · have heq : p = 115720537308481 := by clear * - hk; omega
    exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 115720537308481)
      (by decide) (by decide) (heq ▸ (hP p hp).1)).elim
  · have heq : p = 231441074616963 := by clear * - hk; omega
    exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 231441074616963)
      (by decide) (by decide) (heq ▸ (hP p hp).1)).elim
  by_cases hs : (i : ℕ) = 15 ∧ (j : ℕ) = 0
  · have hkEq : k = 32768 := by
      rw [hform, hs.1, hs.2]
      decide
    exact Or.inl (by clear * - hk hkEq; omega)
  have hCheck := checked_successor1073733343 j i hi0 (hform ▸ hklim) (not_and_or.mp hs)
  have hpEq : p = 1073733343 * (2 ^ (i : ℕ) * 53 ^ (j : ℕ)) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  exact (Nat.not_prime_of_dvd_of_lt hCheck.2.2 hCheck.1 hCheck.2.1 (hpEq ▸ (hP p hp).1)).elim

end OMA.Erdos1052Z53With421.Branch6781
