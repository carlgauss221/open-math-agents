import Erdos1052H2Z53Source176383
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

open private core_with_430783_subset from Erdos1052H2Z53CutoffWith430783

private def suppliedPrime : Fin 7 → ℕ := ![1438207, 131071, 53887, 4194271, 3471847, 524287, 16777183]

private def smallSources : Fin 7 → Finset ℕ := ![
  {304899883}, {4194271, 67108351}, {107773, 1210948663},
  {33554167}, {111099103}, {1048573, 16777183, 1778381503, 11781777463},
  {14227051183, 227632818943}]

private def divisorRow (t j : ℕ) : Array ℕ :=
  match t, j with
  | 0, 0 => #[0, 709, 3, 5, 3, 29, 3, 5, 3, 7, 3, 5, 3, 2137, 3]
  | 0, 1 => #[0, 3, 0, 3, 5, 3, 19, 3, 5]
  | 0, 2 => #[0, 5, 3, 18049]
  | 1, 0 => #[0, 11, 3, 13, 3, 0, 3, 71, 3, 0, 3, 11, 3, 8941, 3]
  | 1, 1 => #[0, 3, 409, 3, 1103, 3, 4273, 3, 31]
  | 1, 2 => #[0, 311, 3, 13]
  | 2, 0 => #[0, 0, 3, 5, 3, 19, 3, 5, 3, 7, 3, 5, 3, 107, 3]
  | 2, 1 => #[0, 3, 1223, 3, 5, 3, 23, 3, 5]
  | 2, 2 => #[0, 5, 3, 0]
  | 3, 0 => #[0, 7, 3, 0, 3, 229, 3, 7, 3, 31, 3, 43, 3, 7, 3]
  | 3, 1 => #[0, 3, 7, 3, 127, 3, 19, 3, 7]
  | 3, 2 => #[0, 197, 3, 7]
  | 4, 0 => #[0, 167, 3, 5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 67, 3]
  | 4, 1 => #[0, 3, 463, 3, 5, 3, 1621, 3, 5]
  | 4, 2 => #[0, 5, 3, 19]
  | 5, 0 => #[0, 0, 3, 5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 59, 3]
  | 5, 1 => #[0, 3, 13, 3, 5, 3, 0, 3, 5]
  | 5, 2 => #[0, 5, 3, 0]
  | 6, 0 => #[0, 5, 3, 19, 3, 5, 3, 17, 3, 5, 3, 33773, 3, 5, 3]
  | 6, 1 => #[0, 3, 5, 3, 0, 3, 5, 3, 0]
  | 6, 2 => #[0, 13, 3, 5]
  | _, _ => #[]

private def checkedSuccessor (t : Fin 7) (i : Fin 15) (j : Fin 3) : Bool :=
  let k := 2 ^ (i : ℕ) * 53 ^ (j : ℕ)
  let p := suppliedPrime t * k - 1
  let d := (divisorRow t j).getD i 0
  if 0 < (i : ℕ) ∧ k < 27134 ∧ p ∉ smallSources t then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (t : Fin 7) (j : Fin 3) : Bool :=
  (List.finRange 15).all fun i => checkedSuccessor t i j

private theorem checked_rows (t : Fin 7) (j : Fin 3) : checkedRow t j = true := by
  fin_cases t <;> fin_cases j <;> rfl

private theorem small_successor_cases (t : Fin 7) {i j : ℕ}
    (hi0 : 0 < i) (hi : i < 15) (hj : j < 3) (hlim : 2 ^ i * 53 ^ j < 27134)
    (hp : (suppliedPrime t * (2 ^ i * 53 ^ j) - 1).Prime) :
    suppliedPrime t * (2 ^ i * 53 ^ j) - 1 ∈ smallSources t := by
  by_contra hn
  have ht := checked_rows t ⟨j, hj⟩
  simp only [checkedRow, List.all_eq_true] at ht
  have hc := ht ⟨i, hi⟩ (by simp)
  have hguard : 0 < i ∧ 2 ^ i * 53 ^ j < 27134 ∧
      suppliedPrime t * (2 ^ i * 53 ^ j) - 1 ∉ smallSources t :=
    ⟨hi0, hlim, hn⟩
  simp only [checkedSuccessor, if_pos hguard, decide_eq_true_eq] at hc
  exact Nat.not_prime_of_dvd_of_lt hc.2.2 hc.1 hc.2.1 hp

private theorem supplier_cases_of_no_1048573 (t : Fin 7) {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hp : p ∈ P) (hbig : 433981 < p) (hd : suppliedPrime t ∣ p + 1) :
    p ∈ smallSources t ∨ suppliedPrime t * 27134 - 1 ≤ p := by
  by_cases hlarge : suppliedPrime t * 27134 - 1 ≤ p
  · exact Or.inr hlarge
  left
  have hsmall := Nat.lt_of_not_ge hlarge
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hk
  have hlim : k < 27134 := by
    apply Nat.lt_of_mul_lt_mul_left (a := suppliedPrime t)
    rw [← hk]
    clear * - hsmall
    omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hqOdd : ¬ 2 ∣ suppliedPrime t := by fin_cases t <;> decide
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left hqOdd
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h176383 := mem_176383_of_no_1048573 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hCore : coreWith430783And176383Conditional ⊆ P :=
    Finset.insert_subset h176383 (core_with_430783_subset hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573)
  have hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 53 := by
    intro r hr hr2 hrdk
    by_contra hr53
    have hrd : r ∣ p + 1 := hk.symm ▸ hrdk.mul_left (suppliedPrime t)
    have h2r := (hr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrdk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ coreWith430783And176383Conditional := by
      by_contra hn
      have hcut := additional_prime_bound_after_forcing_176383 hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573 r hrP hn
      clear * - hcut hrSmall hlim
      omega
    have hcases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 127 ∨ r = 211 ∨
        r = 421 ∨ r = 3391 ∨ r = 6781 := by
      simp only [coreWith430783And176383Conditional, coreWith430783, coreWithout107773With433981,
        coreWithout107773With524287, coreWithout107773With216991, coreWith53887And131071,
        core6781, Finset.mem_insert, Finset.mem_singleton] at hrCore
      clear * - hrCore hrSmall hlim
      omega
    have assigned_supplier {s : ℕ} (hs : s ∈ P) (hsd : r ∣ s + 1)
        (hsSmall : s ≤ 433981) : False := by
      have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp s hs hrd hsd
      exact (not_le_of_gt hbig) (heq.symm ▸ hsSmall)
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact assigned_supplier (hCore (by decide : 5 ∈ _)) (by decide) (by decide)
    · exact h5no p hp hrd
    · exact assigned_supplier (hCore (by decide : 13 ∈ _)) (by decide) (by decide)
    · exact assigned_supplier h176383 (by decide) (by decide)
    · exact assigned_supplier (hCore (by decide : 430783 ∈ _)) (by decide) (by decide)
    · exact assigned_supplier (hCore (by decide : 421 ∈ _)) (by decide) (by decide)
    · exact assigned_supplier (hCore (by decide : 53887 ∈ _)) (by decide) (by decide)
    · exact assigned_supplier (hCore (by decide : 6781 ∈ _)) (by decide) (by decide)
    · exact assigned_supplier (hCore (by decide : 216991 ∈ _)) (by decide) (by decide)
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi0 : 0 < i := by
    by_contra! h
    have hi := Nat.eq_zero_of_le_zero h
    rw [hform, hi, pow_zero, one_mul] at hkEven
    exact (by decide : ¬ (2 : ℕ) ∣ 53) (Nat.prime_two.dvd_of_dvd_pow hkEven)
  have hi : i < 15 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hle := Nat.le_mul_of_pos_right (2 ^ i) (by positivity : 0 < 53 ^ j)
    exact (not_le_of_gt hlim) ((by decide : 27134 ≤ 2 ^ 15).trans (hpow.trans (hform ▸ hle)))
  have hj : j < 3 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) h
    have hle := Nat.le_mul_of_pos_left (53 ^ j) (by positivity : 0 < 2 ^ i)
    exact (not_le_of_gt hlim) ((by decide : 27134 ≤ 53 ^ 3).trans (hpow.trans (hform ▸ hle)))
  have hpEq : p = suppliedPrime t * (2 ^ i * 53 ^ j) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hPr := (hP p hp).1
  rw [hpEq] at hPr ⊢
  exact small_successor_cases t hi0 hi hj (hform ▸ hlim) hPr

/-- The small simple suppliers of 1438207 in the branch without 107773 or 1048573. -/
theorem supplier_1438207_cases_of_no_1048573 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hp : p ∈ P) (hd : 1438207 ∣ p + 1) : p = 304899883 ∨ 39024308737 ≤ p := by
  have hbig : 433981 < p := by
    exact (by decide : 433981 < 37393381).trans_le
      (supplier_1438207_lower_of_mem_6781 hP hzP E hm4 hm ((by decide : 3 ≤ 32).trans he) hp hd)
  have hcases := supplier_cases_of_no_1048573 (0 : Fin 7) hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hbig hd
  simpa [smallSources, suppliedPrime] using hcases

/-- The small simple suppliers of 131071 in the branch without 107773 or 1048573. -/
theorem supplier_131071_cases_of_no_1048573 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hp : p ∈ P) (hd : 131071 ∣ p + 1) : p = 4194271 ∨ p = 67108351 ∨ 3556480513 ≤ p := by
  have hbig : 433981 < p := by
    rcases supplier_131071_cutoff_of_mem_6781 hP hzP E hm4 hm
      ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 hp hd with rfl | hfar
    · decide
    · exact (by decide : 433981 < 13631383).trans_le hfar
  have hcases := supplier_cases_of_no_1048573 (1 : Fin 7) hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hbig hd
  simpa [smallSources, suppliedPrime, or_assoc] using hcases

/-- The small simple suppliers of 53887 in the branch without 107773 or 1048573. -/
theorem supplier_53887_cases_of_no_1048573 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hp : p ∈ P) (hd : 53887 ∣ p + 1) : p = 1210948663 ∨ 1462169857 ≤ p := by
  have hbig : 433981 < p := by
    exact (by decide : 433981 < 55180287).trans_le
      (Source53887.supplier_53887_far_of_no_107773 hP hzP E hm4 hm
        ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887 hn107773 hp hd)
  have hcases := supplier_cases_of_no_1048573 (2 : Fin 7) hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hbig hd
  rcases hcases with hnear | hfar
  · have hcases : p = 107773 ∨ p = 1210948663 := by simpa [smallSources] using hnear
    exact Or.inl (hcases.resolve_left (fun heq => hn107773 (heq ▸ hp)))
  · exact Or.inr hfar

/-- The simple suppliers of 4194271 below 113807349313 in this branch. -/
theorem supplier_4194271_cases_of_no_1048573 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hp : p ∈ P) (hd : 4194271 ∣ p + 1) : p = 33554167 ∨ 113807349313 ≤ p := by
  have hbig : 433981 < p :=
    (by decide : 433981 < 33554167).trans_le (supplier_4194271_lower (hP p hp).1 (hP p hp).2 hd)
  have hcases := supplier_cases_of_no_1048573 (3 : Fin 7) hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hbig hd
  simpa [smallSources, suppliedPrime] using hcases

/-- The simple suppliers of 3471847 below 94205096497 in this branch. -/
theorem supplier_3471847_cases_of_no_1048573 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hp : p ∈ P) (hd : 3471847 ∣ p + 1) : p = 111099103 ∨ 94205096497 ≤ p := by
  have hbig : 433981 < p :=
    (by decide : 433981 < 90268021).trans_le
      (supplier_3471847_arithmetic_lower (hP p hp).1 (hP p hp).2 hd)
  have hcases := supplier_cases_of_no_1048573 (4 : Fin 7) hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hbig hd
  simpa [smallSources, suppliedPrime] using hcases

/-- The simple suppliers of 524287 below 14226003457 in this branch. -/
theorem supplier_524287_cases_of_no_1048573 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hp : p ∈ P) (hd : 524287 ∣ p + 1) : p = 16777183 ∨ p = 1778381503 ∨ p = 11781777463 ∨ 14226003457 ≤ p := by
  have hpLower := (supplier_524287_cutoff hP E hm4 hp hd).resolve_left
    (fun heq => hn1048573 (heq ▸ hp))
  have hbig : 433981 < p := (by decide : 433981 < 16777183).trans_le hpLower
  have hcases := supplier_cases_of_no_1048573 (5 : Fin 7) hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hbig hd
  rcases hcases with hnear | hfar
  · have hnear : p = 1048573 ∨ p = 16777183 ∨ p = 1778381503 ∨ p = 11781777463 := by
      simpa [smallSources, or_assoc] using hnear
    rcases hnear.resolve_left (fun heq => hn1048573 (heq ▸ hp)) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr hfar))

/-- The simple suppliers of 16777183 below 455232083521 in the 6781 branch. -/
theorem supplier_16777183_cases_of_no_1048573 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hp : p ∈ P) (hd : 16777183 ∣ p + 1) :
    p = 14227051183 ∨ p = 227632818943 ∨ 455232083521 ≤ p := by
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hbig : 433981 < p := by clear * - hk hkpos; omega
  have hcases := supplier_cases_of_no_1048573 (6 : Fin 7) hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hbig ⟨k, hk⟩
  simpa [smallSources, suppliedPrime, or_assoc] using hcases

private theorem not_dvd_even_power_add_one_16777183 {a k : ℕ}
    (hq : Nat.Prime 16777183) (hk : k % 2 = 0) : ¬ 16777183 ∣ a ^ k + 1 := by
  intro hd
  let hPrime : Fact (Nat.Prime 16777183) := ⟨hq⟩
  have hmod := (ZMod.natCast_eq_zero_iff (a ^ k + 1) 16777183).mpr hd
  push_cast at hmod
  have hneg : (a : ZMod 16777183) ^ k = -1 := eq_neg_of_add_eq_zero_left hmod
  let u : ZMod 16777183 := (a : ZMod 16777183) ^ (k / 2)
  have hsq : u ^ 2 = -1 := by
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm, show 2 * (k / 2) = k by omega]
    exact hneg
  have hn : u ≠ 0 := by
    intro hu
    simp [hu] at hsq
  have hfull : u ^ 16777182 = 1 := ZMod.pow_card_sub_one_eq_one hn
  have hhalf : (u ^ 2) ^ 8388591 = 1 := by rw [← pow_mul]; exact hfull
  rw [hsq, (show Odd (8388591 : ℕ) by decide).neg_one_pow] at hhalf
  have htwo : ((2 : ℕ) : ZMod 16777183) = 0 := calc
    ((2 : ℕ) : ZMod 16777183) = 1 + 1 := by norm_num
    _ = -1 + 1 := by rw [hhalf]
    _ = 0 := neg_add_cancel _
  exact (by decide : ¬ 16777183 ∣ (2 : ℕ)) ((ZMod.natCast_eq_zero_iff 2 16777183).mp htwo)

/-- When 16777183 occurs and e is even, the simple supplier is unique. -/
theorem simple_supplier_16777183_cases_of_no_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (he2 : e % 2 = 0) (hq : 16777183 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 16777183 ∣ p + 1 ∧
      (p = 14227051183 ∨ p = 227632818943 ∨ 455232083521 ≤ p) := by
  have hqPrime := (hP _ hq).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := Source53887.supply_of_balance hP E hq (by decide)
    (not_dvd_even_power_add_one_16777183 hqPrime (by omega))
    (not_dvd_even_power_add_one_16777183 hqPrime he2)
  exact ⟨p, ⟨hp, hd, supplier_16777183_cases_of_no_1048573 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch6781
