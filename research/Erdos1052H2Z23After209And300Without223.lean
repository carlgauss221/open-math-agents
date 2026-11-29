import Erdos1052H2Z23Source300475393654783With209

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private def cofactor (r : Fin 2) : ℕ := ![1, 1685503] r

-- Each composite candidate within the cutoff has a checked proper divisor.
private def divisor (i j r : ℕ) : ℕ :=
  match i, j, r with
  | 0, 6, 1 => 2
  | 1, 6, 1 => 11
  | 1, 10, 0 => 10082447
  | 2, 10, 0 => 3
  | 3, 5, 1 => 3
  | 3, 10, 0 => 17
  | 4, 5, 1 => 7
  | 4, 10, 0 => 3
  | 5, 5, 1 => 3
  | 5, 9, 0 => 3
  | 6, 9, 0 => 7
  | 7, 4, 1 => 31
  | 7, 9, 0 => 3
  | 8, 4, 1 => 3
  | 8, 9, 0 => 6451
  | 9, 4, 1 => 5
  | 10, 4, 1 => 3
  | 10, 8, 0 => 3
  | 11, 8, 0 => 31
  | 12, 3, 1 => 5
  | 12, 8, 0 => 3
  | 13, 3, 1 => 3
  | 13, 8, 0 => 7
  | 14, 7, 0 => 7
  | 15, 7, 0 => 3
  | 16, 2, 1 => 3
  | 17, 2, 1 => 79
  | 17, 7, 0 => 3
  | 18, 2, 1 => 3
  | 19, 2, 1 => 5
  | 19, 6, 0 => 919
  | 20, 6, 0 => 3
  | 21, 1, 1 => 3
  | 21, 6, 0 => 7
  | 22, 1, 1 => 5
  | 22, 6, 0 => 3
  | 23, 1, 1 => 3
  | 24, 5, 0 => 509
  | 25, 0, 1 => 5
  | 25, 5, 0 => 3
  | 26, 0, 1 => 3
  | 26, 5, 0 => 19
  | 27, 0, 1 => 7
  | 28, 0, 1 => 3
  | 28, 4, 0 => 3
  | 29, 4, 0 => 7
  | 30, 4, 0 => 3
  | 31, 4, 0 => 73
  | 33, 3, 0 => 3
  | 34, 3, 0 => 43
  | 35, 3, 0 => 3
  | 37, 2, 0 => 7
  | 38, 2, 0 => 3
  | 39, 2, 0 => 17
  | 40, 2, 0 => 3
  | 42, 1, 0 => 2053
  | 43, 1, 0 => 3
  | 44, 1, 0 => 7
  | 46, 0, 0 => 3
  | 47, 0, 0 => 2351
  | 48, 0, 0 => 3
  | 49, 0, 0 => 127
  | _, _, _ => 0

private def value (i : Fin 50) (j : Fin 11) (r : Fin 2) : ℕ :=
  2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactor r - 1

private def checked (i : Fin 50) (j : Fin 11) (r : Fin 2) : Bool :=
  let p := value i j r
  let d := divisor i j r
  if 54048117153749 ≤ p ∧ p < 671990251552765 ∧
      p ≠ 223138640494591 ∧ p ≠ 335995125776383 ∧ p ≠ 650395101691903 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checked_row (i : Fin 50) :
    (List.finRange 11).all (fun j => (List.finRange 2).all (checked i j)) = true := by
  fin_cases i <;> rfl

private theorem checked_prime_cases {p : ℕ} (hp : p.Prime)
    (hlo : 54048117153749 ≤ p) (hhi : p < 671990251552765)
    (hform : ∃ k l : ℕ, ∃ r : Fin 2, p + 1 = 2 ^ k * 23 ^ l * cofactor r) :
    p = 223138640494591 ∨ p = 335995125776383 ∨ p = 650395101691903 := by
  by_contra! hne
  obtain ⟨k, l, r, hform⟩ := hform
  have h2le := Nat.le_of_dvd (Nat.succ_pos p) (hform ▸
    ((dvd_mul_right (2 ^ k) (23 ^ l)).trans (dvd_mul_right _ (cofactor r))))
  have h23le := Nat.le_of_dvd (Nat.succ_pos p) (hform ▸
    ((dvd_mul_left (23 ^ l) (2 ^ k)).trans (dvd_mul_right _ (cofactor r))))
  have hk : k < 50 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    clear * - h h2le hhi
    omega
  have hl : l < 11 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hge
    clear * - h h23le hhi
    omega
  let i : Fin 50 := ⟨k, hk⟩
  let j : Fin 11 := ⟨l, hl⟩
  have hcell := List.all_eq_true.mp ((List.all_eq_true.mp (checked_row i)) j (by simp)) r (by simp)
  have hcond : 54048117153749 ≤ p ∧ p < 671990251552765 ∧
      p ≠ 223138640494591 ∧ p ≠ 335995125776383 ∧ p ≠ 650395101691903 :=
    ⟨hlo, hhi, hne.1, hne.2.1, hne.2.2⟩
  have hd : 1 < divisor i j r ∧ divisor i j r < p ∧ divisor i j r ∣ p := by
    apply of_decide_eq_true
    simpa only [checked, value, i, j, ← hform, Nat.add_sub_cancel, if_pos hcond] using hcell
  exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1 hp

private theorem small_extra_prime_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith209027057214463And300475393654783 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hpout : p ∉ coreWith209027057214463And300475393654783)
    (hhi : p < 671990251552765)
    (hFactor : ∀ r, r.Prime → r ≠ 2 → r ∈ P → r ∣ p + 1 →
      r ∈ coreWith209027057214463And300475393654783) :
    p = 223138640494591 ∨ p = 335995125776383 ∨ p = 650395101691903 := by
  have hCore209 : coreWith209027057214463 ⊆ P :=
    (by decide : coreWith209027057214463 ⊆ coreWith209027057214463And300475393654783).trans hCore
  have hlo := extra_prime_ge_54048117153749_of_209027057214463 hP E hCore209 hp
    (fun h => hpout (Finset.mem_insert_of_mem h))
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP (by norm_num : Nat.Prime 23) (by decide) E hm
  have hCore150 : coreWith150220152141823 ⊆ P :=
    (by decide : coreWith150220152141823 ⊆ coreWith209027057214463And300475393654783).trans hCore
  have hCore283 : coreWith283904049151 ⊆ P :=
    (by decide : coreWith283904049151 ⊆ coreWith209027057214463And300475393654783).trans hCore
  have hCore1168 : coreWith1168953960703 ⊆ P :=
    (by decide : coreWith1168953960703 ⊆ coreWith209027057214463And300475393654783).trans hCore
  have hCore9087 : coreWith9087613927423 ⊆ P :=
    (by decide : coreWith9087613927423 ⊆ coreWith209027057214463And300475393654783).trans hCore
  have hsupplied : ∀ r ∈ coreWith209027057214463And300475393654783,
      r = 5 ∨ r = 1685503 ∨ r = 283904049151 ∨ r = 1168953960703 ∨
      r = 9087613927423 ∨ r = 150220152141823 ∨ r = 209027057214463 ∨ r = 300475393654783 ∨
      ∃ s ∈ coreWith209027057214463And300475393654783, r ∣ s + 1 := by decide
  have hOdd (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ p + 1) :
      r = 23 ∨ r = 1685503 := by
    by_cases hr23 : r = 23
    · exact Or.inl hr23
    right
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hrd
    have hc := hFactor r hr hr2 hrP hrd
    rcases hsupplied r hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨s, hs, hsd⟩
    · exact (h5no p hp hrd).elim
    · rfl
    · exact ((not_lt_of_ge (supplier_283904049151_ge_307579375617800191
        hP E hm hCore283 hp hrd)) (hhi.trans (by decide))).elim
    · exact ((not_lt_of_ge (supplier_1168953960703_ge_2394017711519743
        hP E hm hCore1168 hp hrd)) (hhi.trans (by decide))).elim
    · exact ((not_lt_of_ge (supplier_9087613927423_ge_18611433323362303
        hP E hm hCore9087 hp hrd)) (hhi.trans (by decide))).elim
    · exact ((not_lt_of_ge (supplier_150220152141823_ge_157517246252264194047
        hP E hm hCore150 hp hrd)) (hhi.trans (by decide))).elim
    · exact ((not_lt_of_ge (supplier_209027057214463_ge_26755463323451263
        hP E hm hCore209 hp hrd)) (hhi.trans (by decide))).elim
    · exact ((not_lt_of_ge (supplier_300475393654783_ge_16206469677802166747167_with_209_and_300
        hP E hm hCore hp hrd)) (hhi.trans (by decide))).elim
    · exact (hpout ((F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s
        (hCore hs) hrd hsd) ▸ hs)).elim
  apply checked_prime_cases (hP p hp).1 hlo hhi
  by_cases h168 : 1685503 ∣ p + 1
  · obtain ⟨u, hu⟩ := h168
    have huPos : u ≠ 0 := by
      intro hu0
      simp [hu0] at hu
    have hPure (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ u) : c = 23 := by
      rcases hOdd c hc hc2 (hu ▸ hcd.mul_left _) with h | rfl
      · exact h
      · have hd2 : (1685503 * 1685503 : ℕ) ∣ p + 1 := by
          rw [hu]
          exact Nat.mul_dvd_mul_left 1685503 hcd
        exact (F6 1685503 hc (by decide) (by decide) p hp hd2).elim
    obtain ⟨k, l, h⟩ := two_pow_mul_pow_of_odd_primes_eq (M := u) (z := 23) huPos hPure
    exact ⟨k, l, 1, by simpa [cofactor, Nat.mul_comm] using hu.trans (congrArg (1685503 * ·) h)⟩
  · obtain ⟨k, l, h⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 23)
      (Nat.succ_ne_zero p) (fun c hc hc2 hcd => (hOdd c hc hc2 hcd).resolve_right
        (fun h => h168 (h ▸ hcd)))
    exact ⟨k, l, 0, by simpa [cofactor] using h⟩

private theorem twice_odd_prime_le_succ {p r : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrd : r ∣ p + 1) : 2 * r ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    have ho := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hcop := (Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm
  exact Nat.le_of_dvd (Nat.succ_pos p) (hcop.mul_dvd_of_dvd_of_dvd h2 hrd)

/-- If 223138640494591 is absent, all simple primes outside the core with 209027057214463
and 300475393654783 are at least 335995125776383. -/
theorem extra_prime_ge_335995125776383_with_209_and_300_without_223 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith209027057214463And300475393654783 ⊆ P)
    (h223 : 223138640494591 ∉ P) {q : ℕ} (hq : q ∈ P)
    (hout : q ∉ coreWith209027057214463And300475393654783) :
    335995125776383 ≤ q := by
  classical
  by_contra! hqhi
  let R := P.filter (fun p => p ∉ coreWith209027057214463And300475393654783)
  have hne : R.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hout⟩⟩
  let p := R.min' hne
  obtain ⟨hp, hpout⟩ := Finset.mem_filter.mp (Finset.min'_mem R hne)
  have hmin : ∀ r ∈ P, r ∉ coreWith209027057214463And300475393654783 → p ≤ r :=
    fun r hr hrout => Finset.min'_le R r (Finset.mem_filter.mpr ⟨hr, hrout⟩)
  have hhi := (hmin q hq hout).trans_lt hqhi
  have hFactor (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrP : r ∈ P)
      (hrd : r ∣ p + 1) : r ∈ coreWith209027057214463And300475393654783 := by
    by_contra hrout
    have h := twice_odd_prime_le_succ (hP p hp).1 (hP p hp).2 hr hr2 hrd
    have hle := hmin r hrP hrout
    have h2 := (hP p hp).1.two_le
    clear * - h hle h2
    omega
  rcases small_extra_prime_cases hP E hm hCore hp hpout (hhi.trans (by decide)) hFactor with h | h | h
  · exact h223 (h ▸ hp)
  · omega
  · omega

/-- Below twice the new cutoff minus one, every further simple prime is one of two
possible suppliers of 1685503. -/
theorem small_extra_prime_cases_with_209_and_300_without_223 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith209027057214463And300475393654783 ⊆ P)
    (h223 : 223138640494591 ∉ P) {p : ℕ} (hp : p ∈ P)
    (hout : p ∉ coreWith209027057214463And300475393654783) (hhi : p < 671990251552765) :
    p = 335995125776383 ∨ p = 650395101691903 := by
  have hFactor (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrP : r ∈ P)
      (hrd : r ∣ p + 1) : r ∈ coreWith209027057214463And300475393654783 := by
    by_contra hrout
    have h := twice_odd_prime_le_succ (hP p hp).1 (hP p hp).2 hr hr2 hrd
    have hle := extra_prime_ge_335995125776383_with_209_and_300_without_223 hP E hm hCore h223 hrP hrout
    clear * - h hle hhi
    omega
  exact (small_extra_prime_cases hP E hm hCore hp hout hhi hFactor).resolve_left
    (fun h => h223 (h ▸ hp))

/-- The two candidates for a small further prime cannot both occur. -/
theorem small_extra_prime_candidates_incompatible {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hp : 335995125776383 ∈ P) (hq : 650395101691903 ∈ P) : False := by
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  exact (by decide : (335995125776383 : ℕ) ≠ 650395101691903)
    (F3 1685503 (by norm_num) (by decide) (by decide) _ hp _ hq (by decide) (by decide))

end OMA.Erdos1052Z23With16927And524287
