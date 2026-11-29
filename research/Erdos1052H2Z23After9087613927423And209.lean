import Erdos1052H2Z23Close223First

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The core after the least extra prime 209027057214463. -/
def core9087613927423And209 : Finset ℕ :=
  insert 209027057214463 coreWith9087613927423

private def cofactor (a : Fin 3) : ℕ := ![1, 1685503, 797372287] a

-- Proper divisors for the excluded entries.
private def divisor (i j a : ℕ) : ℕ :=
  match i, j, a with
  | 0, 4, 2 => 2
  | 0, 6, 1 => 2
  | 3, 10, 0 => 17
  | 5, 3, 2 => 3
  | 5, 5, 1 => 3
  | 7, 9, 0 => 3
  | 9, 2, 2 => 5
  | 9, 4, 1 => 5
  | 12, 8, 0 => 3
  | 18, 2, 1 => 3
  | 19, 0, 2 => 5
  | 21, 6, 0 => 7
  | 23, 1, 1 => 3
  | 25, 5, 0 => 3
  | 27, 0, 1 => 7
  | 30, 4, 0 => 3
  | 34, 3, 0 => 43
  | 39, 2, 0 => 17
  | 44, 1, 0 => 7
  | 48, 0, 0 => 3
  | _, _, _ => 0

private def value (i : Fin 49) (j : Fin 11) (a : Fin 3) : ℕ :=
  2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactor a - 1

private def checked (i : Fin 49) (j : Fin 11) (a : Fin 3) : Bool :=
  let p := value i j a
  let d := divisor i j a
  if 209027057214464 ≤ p ∧ p < 418054114428925 ∧
      p ≠ 223138640494591 ∧ p ≠ 300475393654783 ∧ p ≠ 335995125776383 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checked_row (i : Fin 49) :
    (List.finRange 11).all (fun j => (List.finRange 3).all (checked i j)) = true := by
  fin_cases i <;> rfl

private theorem checked_prime_cases {p : ℕ} (hp : p.Prime)
    (hlo : 209027057214464 ≤ p) (hhi : p < 418054114428925)
    (hform : ∃ k l : ℕ, ∃ a : Fin 3, p + 1 = 2 ^ k * 23 ^ l * cofactor a) :
    p = 223138640494591 ∨ p = 300475393654783 ∨ p = 335995125776383 := by
  by_contra! hne
  obtain ⟨k, l, a, hform⟩ := hform
  have h2le := Nat.le_of_dvd (Nat.succ_pos p) (hform ▸
    ((dvd_mul_right (2 ^ k) (23 ^ l)).trans (dvd_mul_right _ (cofactor a))))
  have h23le := Nat.le_of_dvd (Nat.succ_pos p) (hform ▸
    ((dvd_mul_left (23 ^ l) (2 ^ k)).trans (dvd_mul_right _ (cofactor a))))
  have hk : k < 49 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    clear * - h h2le hhi
    omega
  have hl : l < 11 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hge
    clear * - h h23le hhi
    omega
  let i : Fin 49 := ⟨k, hk⟩
  let j : Fin 11 := ⟨l, hl⟩
  have hcell := List.all_eq_true.mp ((List.all_eq_true.mp (checked_row i)) j (by simp)) a (by simp)
  have hcond : 209027057214464 ≤ p ∧ p < 418054114428925 ∧
      p ≠ 223138640494591 ∧ p ≠ 300475393654783 ∧ p ≠ 335995125776383 :=
    ⟨hlo, hhi, hne.1, hne.2.1, hne.2.2⟩
  have hd : 1 < divisor i j a ∧ divisor i j a < p ∧ divisor i j a ∣ p := by
    apply of_decide_eq_true
    simpa only [checked, value, i, j, ← hform, Nat.add_sub_cancel, if_pos hcond] using hcell
  exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1 hp

/-- Every simple prime outside the enlarged 9087613927423 core exceeds 209027057214463. -/
theorem extra_prime_ge_209027057214464_of_9087613927423_and_209 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core9087613927423And209 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core9087613927423And209) :
    209027057214464 ≤ p := by
  have hCore9087 := (by decide : coreWith9087613927423 ⊆ core9087613927423And209).trans hCore
  obtain ⟨q, _, _, hq, hMin⟩ :=
    least_additional_prime_eq_209027057214463_of_9087613927423 hP E hm he heEven hCore9087
  have hlo := hMin p hp (fun h => hout (Finset.mem_insert_of_mem h))
  have hne : p ≠ 209027057214463 := fun h => hout (h ▸ Finset.mem_insert_self _ _)
  omega

/-- Below 418054114428925, only three further simple primes can occur in the enlarged core. -/
theorem small_extra_prime_cases_of_9087613927423_and_209 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core9087613927423And209 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core9087613927423And209) (hhi : p < 418054114428925) :
    p = 223138640494591 ∨ p = 300475393654783 ∨ p = 335995125776383 := by
  have hlo := extra_prime_ge_209027057214464_of_9087613927423_and_209 hP E hm he heEven hCore hp hout
  have hCore9087 := (by decide : coreWith9087613927423 ⊆ core9087613927423And209).trans hCore
  have hP2 : 2 ∣ p + 1 := by
    have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    clear * - ho
    omega
  have twice_le (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ p + 1) : 2 * r ≤ p + 1 :=
    Nat.le_of_dvd (Nat.succ_pos p)
      (((Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm).mul_dvd_of_dvd_of_dvd hP2 hrd)
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hrd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hrd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hsupplied : ∀ r ∈ core9087613927423And209,
      r = 5 ∨ r = 1685503 ∨ r = 797372287 ∨ r = 138657247 ∨ r = 283904049151 ∨
      r = 1168953960703 ∨ r = 9087613927423 ∨ r = 209027057214463 ∨
      ∃ s ∈ core9087613927423And209, r ∣ s + 1 := by decide
  have hOdd (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ p + 1) :
      r = 23 ∨ r = 1685503 ∨ r = 797372287 := by
    by_cases hr23 : r = 23
    · exact Or.inl hr23
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hrd
    have hrC : r ∈ core9087613927423And209 := by
      by_contra hnot
      have hrlo := extra_prime_ge_209027057214464_of_9087613927423_and_209
        hP E hm he heEven hCore hrP hnot
      have hrle := twice_le r hr hr2 hrd
      clear * - hrle hrlo hhi
      omega
    rcases hsupplied r hrC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨s, hsC, hsd⟩
    · exact (h5no p hp hrd).elim
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · have hc := supplier_138657247_gap_with_9087613927423 hP E hm he heEven hCore9087 hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_283904049151_ge_307579375617800191 hP E hm
        ((by decide : coreWith283904049151 ⊆ core9087613927423And209).trans hCore) hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_1168953960703_ge_2394017711519743 hP E hm
        ((by decide : coreWith1168953960703 ⊆ core9087613927423And209).trans hCore) hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_9087613927423_ge_18611433323362303 hP E hm hCore9087 hp hrd
      clear * - hc hhi
      omega
    · have hc := twice_le _ hr hr2 hrd
      clear * - hc hhi
      omega
    · exact (hout ((F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s
        (hCore hsC) hrd hsd) ▸ hsC)).elim
  have hNotBoth : ¬ (1685503 ∣ p + 1 ∧ 797372287 ∣ p + 1) := by
    rintro ⟨h168, h797⟩
    have hA := (hP 1685503 (hCore (by decide))).1
    have hB := (hP 797372287 (hCore (by decide))).1
    have hc := Nat.le_of_dvd (Nat.succ_pos p)
      (((Nat.coprime_primes hA hB).mpr (by decide)).mul_dvd_of_dvd_of_dvd h168 h797)
    clear * - hc hhi
    omega
  obtain ⟨a, haD, haOdd⟩ : ∃ a : Fin 3, cofactor a ∣ p + 1 ∧
      ∀ r, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 23 ∨ r = cofactor a := by
    by_cases h168 : 1685503 ∣ p + 1
    · refine ⟨1, h168, ?_⟩
      intro r hr hr2 hrd
      rcases hOdd r hr hr2 hrd with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hNotBoth ⟨h168, h ▸ hrd⟩).elim
    by_cases h797 : 797372287 ∣ p + 1
    · refine ⟨2, h797, ?_⟩
      intro r hr hr2 hrd
      rcases hOdd r hr hr2 hrd with h | h | h
      · exact Or.inl h
      · exact (h168 (h ▸ hrd)).elim
      · exact Or.inr h
    · refine ⟨0, one_dvd _, ?_⟩
      intro r hr hr2 hrd
      rcases hOdd r hr hr2 hrd with h | h | h
      · exact Or.inl h
      · exact (h168 (h ▸ hrd)).elim
      · exact (h797 (h ▸ hrd)).elim
  obtain ⟨t, ht⟩ := haD
  have htPos : t ≠ 0 := by
    intro h
    simp [h] at ht
  have hPure (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) : r = 23 := by
    by_contra hr23
    have hrD : r ∣ p + 1 := ht ▸ hrd.mul_left _
    have hrEq := (haOdd r hr hr2 hrD).resolve_left hr23
    have hSquared : r * r ∣ p + 1 := by
      rw [ht, ← hrEq]
      exact Nat.mul_dvd_mul_left r hrd
    exact F6 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hSquared
  obtain ⟨k, l, hk⟩ := two_pow_mul_pow_of_odd_primes_eq (M := t) (z := 23) htPos hPure
  exact checked_prime_cases (hP p hp).1 hlo hhi ⟨k, l, a, by rw [ht, hk]; ac_rfl⟩

/-- If the three candidates are absent, every extra simple prime is at least 418054114428925. -/
theorem extra_prime_ge_418054114428925_without_three_candidates {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core9087613927423And209 ⊆ P)
    (h223 : 223138640494591 ∉ P) (h300 : 300475393654783 ∉ P) (h335 : 335995125776383 ∉ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core9087613927423And209) : 418054114428925 ≤ p := by
  by_contra! hlt
  rcases small_extra_prime_cases_of_9087613927423_and_209 hP E hm he heEven hCore hp hout hlt with
      rfl | rfl | rfl
  · exact h223 hp
  · exact h300 hp
  · exact h335 hp

end OMA.Erdos1052Z23With16927And524287
