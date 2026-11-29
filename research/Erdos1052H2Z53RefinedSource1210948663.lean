import Erdos1052H2Z53Source1210948663
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private core_subset from Erdos1052H2Z53After4194271
open private initialCore extendedCore extended_core_upper from Erdos1052H2Z53After46019263
open private not_dvd_even_power_add_one_1210948663 from Erdos1052H2Z53Source1210948663

private def pureDivisorTable : Fin 4 → Array ℕ := ![
  #[0, 5, 3, 7, 3, 5, 3, 0, 3, 5, 3, 13, 3, 5, 3, 7, 3, 5, 3, 61, 3, 5],
  #[0, 3, 5, 3, 7, 3, 5, 3, 31, 3, 5, 3, 19, 3, 5, 3],
  #[0, 19, 3, 5, 3, 7, 3, 5, 3, 67],
  #[0, 3, 11, 3, 5]]

private theorem checked_pure_successor (j : Fin 4) : ∀ i : Fin 22,
    0 < (i : ℕ) → 2 ^ (i : ℕ) * 53 ^ (j : ℕ) < 2876414 →
    (i : ℕ) ≠ 7 ∨ (j : ℕ) ≠ 0 →
    let p := 1210948663 * (2 ^ (i : ℕ) * 53 ^ (j : ℕ)) - 1
    let d := (pureDivisorTable j).getD i 0
    1 < d ∧ d < p ∧ d ∣ p := by
  fin_cases j <;> decide +kernel

private def mixedDivisors176383 : Array ℕ := #[0, 7, 3, 13, 253081, 3, 1613, 5, 3]
private def mixedDivisors430783 : Array ℕ := #[0, 6922801, 3]

private theorem checked_mixed_successor176383 : ∀ i : Fin 9, 0 < (i : ℕ) →
    let p := 1210948663 * (352766 * (i : ℕ)) - 1
    let d := mixedDivisors176383.getD i 0
    1 < d ∧ d < p ∧ d ∣ p := by decide +kernel

private theorem checked_mixed_successor430783 : ∀ i : Fin 3, 0 < (i : ℕ) →
    let p := 1210948663 * (861566 * (i : ℕ)) - 1
    let d := mixedDivisors430783.getD i 0
    1 < d ∧ d < p ∧ d ∣ p := by decide +kernel

private theorem covered_small_sources : ∀ r ∈ extendedCore, r < 1438207 →
    r = 5 ∨ r = 53887 ∨ r = 176383 ∨ r = 430783 ∨ ∃ s ∈ extendedCore, r ∣ s + 1 := by
  decide +kernel

/-- The simple supplier of 1210948663 is 155001428863 or at least 3483189687534481. -/
theorem refined_supplier_1210948663_cases_after_46019263 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r)
    (h1210948663 : 1210948663 ∈ P) (hp : p ∈ P) (hd : 1210948663 ∣ p + 1) :
    p = 155001428863 ∨ 3483189687534481 ≤ p := by
  by_cases hfar : 3483189687534481 ≤ p
  · exact Or.inr hfar
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hklim : k < 2876414 := by clear * - hk hfar; omega
  have hOdd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hTwo : 2 ∣ p + 1 := by clear * - hOdd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ hTwo)).resolve_left (by decide)
  have hpBig : 1210948663 < p := by
    have hkge := Nat.le_of_dvd hkpos hkEven
    clear * - hkge hk
    omega
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3source⟩ := setup5 hP hz (by decide) E hm4
  have hNo3 : ¬ 3 ∣ k := by
    intro h
    have hp5 := h3source p hp (hk.symm ▸ h.mul_left 1210948663)
    clear * - hp5 hpBig
    omega
  have hNo176 : ¬ 176383 ∣ k := by
    intro h
    obtain ⟨d, hd⟩ := (show Nat.Coprime 2 176383 by decide).mul_dvd_of_dvd_of_dvd hkEven h
    have hdEq : k = 352766 * d := hd
    have hd0 : 0 < d := by clear * - hkpos hdEq; omega
    have hdLim : d < 9 := by clear * - hklim hdEq; omega
    have hCheck := checked_mixed_successor176383 ⟨d, hdLim⟩ hd0
    have hpEq : p = 1210948663 * (352766 * d) - 1 := by rw [← hdEq, ← hk, Nat.add_sub_cancel]
    exact Nat.not_prime_of_dvd_of_lt hCheck.2.2 hCheck.1 hCheck.2.1 (hpEq ▸ (hP p hp).1)
  have hNo430 : ¬ 430783 ∣ k := by
    intro h
    obtain ⟨d, hd⟩ := (show Nat.Coprime 2 430783 by decide).mul_dvd_of_dvd_of_dvd hkEven h
    have hdEq : k = 861566 * d := hd
    have hd0 : 0 < d := by clear * - hkpos hdEq; omega
    have hdLim : d < 3 := by
      by_contra! hnot
      have hd3 : d = 3 := by clear * - hnot hklim hdEq; omega
      exact hNo3 ⟨861566, by clear * - hdEq hd3; omega⟩
    have hCheck := checked_mixed_successor430783 ⟨d, hdLim⟩ hd0
    have hpEq : p = 1210948663 * (861566 * d) - 1 := by rw [← hdEq, ← hk, Nat.add_sub_cancel]
    exact Nat.not_prime_of_dvd_of_lt hCheck.2.2 hCheck.1 hCheck.2.1 (hpEq ▸ (hP p hp).1)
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
    have hrd : r ∣ p + 1 := hk.symm ▸ hrdk.mul_left 1210948663
    have h2r := (hr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrdk
    have hrBound := Nat.le_of_dvd hkpos h2r
    have hrSmall : r < 1438207 := by clear * - hrBound hklim; omega
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ extendedCore := by
      suffices hrInit : r ∈ initialCore from Finset.mem_insert_of_mem hrInit
      by_contra hn
      have hb := hmin r hrP hn
      clear * - hb hrSmall
      omega
    rcases covered_small_sources r hrCore hrSmall with rfl | rfl | rfl | rfl | ⟨t, ht, htd⟩
    · exact h5no p hp hrd
    · exact (ne_of_gt hpBig) (F3 53887 hr hr2 (by decide) p hp 1210948663 h1210948663 hrd (by decide))
    · exact hNo176 hrdk
    · exact hNo430 hrdk
    · have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp t (hCore ht) hrd htd
      exact (not_le_of_gt ((by decide : 46019263 < 1210948663).trans hpBig)) (heq.symm ▸ extended_core_upper t ht)
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  by_cases hFirst : i = 7 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := hFirst
    have hkEq : k = 128 := hform.trans (by decide)
    exact Or.inl (by clear * - hk hkEq; omega)
  have hi0 : 0 < i := by
    by_contra! hn
    have hiZero := Nat.eq_zero_of_le_zero hn
    rw [hform, hiZero, pow_zero, one_mul] at hkEven
    exact (by decide : ¬ (2 : ℕ) ∣ 53) (Nat.prime_two.dvd_of_dvd_pow hkEven)
  have hi : i < 22 := by
    by_contra! hn
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
    have hle := Nat.le_mul_of_pos_right (2 ^ i) (by positivity : 0 < 53 ^ j)
    exact (not_le_of_gt hklim) ((by decide : 2876414 ≤ 2 ^ 22).trans (hpow.trans (hform ▸ hle)))
  have hj : j < 4 := by
    by_contra! hn
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hn
    have hle := Nat.le_mul_of_pos_left (53 ^ j) (by positivity : 0 < 2 ^ i)
    exact (not_le_of_gt hklim) ((by decide : 2876414 ≤ 53 ^ 4).trans (hpow.trans (hform ▸ hle)))
  have hCheck := checked_pure_successor ⟨j, hj⟩ ⟨i, hi⟩ hi0 (hform ▸ hklim) (not_and_or.mp hFirst)
  have hpEq : p = 1210948663 * (2 ^ i * 53 ^ j) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  exact (Nat.not_prime_of_dvd_of_lt hCheck.2.2 hCheck.1 hCheck.2.1 (hpEq ▸ (hP p hp).1)).elim

/-- For even e, the simple supplier of 1210948663 is unique and satisfies the certified gap. -/
theorem refined_simple_supplier_of_1210948663_after_46019263 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) (h46019263 : 46019263 ∈ P)
    (hmin : ∀ r ∈ P, r ∉ initialCore → 46019263 ≤ r)
    (h1210948663 : 1210948663 ∈ P) (he2 : e % 2 = 0) :
    ∃! p : ℕ, p ∈ P ∧ 1210948663 ∣ p + 1 ∧
      (p = 155001428863 ∨ 3483189687534481 ≤ p) := by
  have hq := (hP _ h1210948663).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := Source53887.supply_of_balance hP E h1210948663 (by decide)
    (not_dvd_even_power_add_one_1210948663 hq (by omega))
    (not_dvd_even_power_add_one_1210948663 hq he2)
  exact ⟨p, ⟨hp, hd, refined_supplier_1210948663_cases_after_46019263 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183 h46019263 hmin h1210948663 hp hd⟩,
    fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch6781
