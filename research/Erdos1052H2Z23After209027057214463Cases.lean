import Erdos1052H2Z23After209027057214463Balance

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

-- For each omitted value 2^i * 23^j - 1 in the interval, record a proper divisor.
private def divisor (i j : ℕ) : ℕ :=
  match i, j with
  | 1, 10 => 8217551
  | 2, 10 => 3
  | 5, 9 => 3
  | 6, 9 => 7
  | 7, 9 => 3
  | 10, 8 => 3
  | 11, 8 => 31
  | 14, 7 => 7
  | 15, 7 => 3
  | 19, 6 => 919
  | 20, 6 => 3
  | 24, 5 => 509
  | 25, 5 => 3
  | 28, 4 => 3
  | 29, 4 => 7
  | 33, 3 => 3
  | 34, 3 => 43
  | 37, 2 => 7
  | 38, 2 => 3
  | 39, 2 => 17
  | 42, 1 => 2053
  | 43, 1 => 3
  | 46, 0 => 3
  | 47, 0 => 2351
  | 48, 0 => 3
  | _, _ => 0

private def verified (i : Fin 49) (j : Fin 11) : Bool :=
  let p := 2 ^ (i : ℕ) * 23 ^ (j : ℕ) - 1
  let d := divisor i j
  if 54048117153749 ≤ p ∧ p < 300475393654784 ∧ p ≠ 223138640494591 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checked_row (i : Fin 49) : (List.finRange 11).all (verified i) = true := by
  fin_cases i <;> rfl

private theorem only_pure_leaf {p k l : ℕ} (hp : p.Prime) (hlo : 54048117153749 ≤ p)
    (hhi : p < 300475393654784) (hform : p + 1 = 2 ^ k * 23 ^ l) :
    p = 223138640494591 := by
  by_contra hne
  have hpos : 0 < p + 1 := Nat.succ_pos p
  have h2le := Nat.le_of_dvd hpos (hform ▸ dvd_mul_right (2 ^ k) (23 ^ l))
  have h23le := Nat.le_of_dvd hpos (hform ▸ dvd_mul_left (23 ^ l) (2 ^ k))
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
  have hcell := (List.all_eq_true.mp (checked_row i)) j (by simp)
  have hcond : 54048117153749 ≤ p ∧ p < 300475393654784 ∧ p ≠ 223138640494591 :=
    ⟨hlo, hhi, hne⟩
  have hd : 1 < divisor i j ∧ divisor i j < p ∧ divisor i j ∣ p := by
    apply of_decide_eq_true
    simpa only [verified, i, j, ← hform, Nat.add_sub_cancel, if_pos hcond] using hcell
  exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1 hp

/-- The least simple prime outside the core with 209027057214463 has two possibilities. -/
theorem least_additional_prime_cases_of_209027057214463 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith209027057214463 ⊆ P) :
    ∃ p ∈ P, p ∉ coreWith209027057214463 ∧ (p = 223138640494591 ∨ p = 300475393654783) ∧
      ∀ q ∈ P, q ∉ coreWith209027057214463 → p ≤ q := by
  classical
  let R := P.filter (fun p => p ∉ coreWith209027057214463)
  obtain ⟨q, hq, hout, hqhi⟩ :=
    exists_additional_prime_below_300475393654784_of_209027057214463 hP E hm he hCore
  have hne : R.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hout⟩⟩
  let p := R.min' hne
  obtain ⟨hp, hpout⟩ := Finset.mem_filter.mp (Finset.min'_mem R hne)
  have hmin : ∀ r ∈ P, r ∉ coreWith209027057214463 → p ≤ r :=
    fun r hr hrout => Finset.min'_le R r (Finset.mem_filter.mpr ⟨hr, hrout⟩)
  have hhi := (hmin q hq hout).trans_lt hqhi
  have hlo := extra_prime_ge_54048117153749_of_209027057214463 hP E hCore hp hpout
  have hCore150 : coreWith150220152141823 ⊆ P :=
    (by decide : coreWith150220152141823 ⊆ coreWith209027057214463).trans hCore
  refine ⟨p, hp, hpout, ?_, hmin⟩
  by_cases h797 : 797372287 ∣ p + 1
  · rcases supplier_797372287_gap_with_150220152141823 hP E hm hCore150 hp h797 with h | h
    · exact Or.inr h
    · exact ((not_lt_of_ge h) (hhi.trans (by decide))).elim
  left
  have hp2 : 2 ∣ p + 1 := by
    have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    clear * - ho
    omega
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP (by norm_num : Nat.Prime 23) (by decide) E hm
  have hCore283 : coreWith283904049151 ⊆ P :=
    (by decide : coreWith283904049151 ⊆ coreWith209027057214463).trans hCore
  have hCore1168 : coreWith1168953960703 ⊆ P :=
    (by decide : coreWith1168953960703 ⊆ coreWith209027057214463).trans hCore
  have hCore9087 : coreWith9087613927423 ⊆ P :=
    (by decide : coreWith9087613927423 ⊆ coreWith209027057214463).trans hCore
  have hsupplied : ∀ r ∈ coreWith209027057214463,
      r = 5 ∨ r = 1685503 ∨ r = 797372287 ∨ r = 283904049151 ∨ r = 1168953960703 ∨
      r = 9087613927423 ∨ r = 150220152141823 ∨ r = 209027057214463 ∨
      ∃ s ∈ coreWith209027057214463, r ∣ s + 1 := by decide
  have hOdd (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ p + 1) : r = 23 := by
    by_contra hr23
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hrd
    have hrC : r ∈ coreWith209027057214463 := by
      by_contra hrout
      have hpr := hmin r hrP hrout
      have hcop := (Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm
      have hBound := Nat.le_of_dvd (Nat.succ_pos p) (hcop.mul_dvd_of_dvd_of_dvd hp2 hrd)
      clear * - hlo hpr hBound
      omega
    rcases hsupplied r hrC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨a, ha, had⟩
    · exact h5no p hp hrd
    · exact (not_lt_of_ge (supplier_1685503_ge_335995125776383_with_209027057214463
        hP E hm hCore hp hrd)) (hhi.trans (by decide))
    · exact h797 hrd
    · exact (not_lt_of_ge (supplier_283904049151_ge_307579375617800191
        hP E hm hCore283 hp hrd)) (hhi.trans (by decide))
    · exact (not_lt_of_ge (supplier_1168953960703_ge_2394017711519743
        hP E hm hCore1168 hp hrd)) (hhi.trans (by decide))
    · exact (not_lt_of_ge (supplier_9087613927423_ge_18611433323362303
        hP E hm hCore9087 hp hrd)) (hhi.trans (by decide))
    · exact (not_lt_of_ge (supplier_150220152141823_ge_157517246252264194047
        hP E hm hCore150 hp hrd)) (hhi.trans (by decide))
    · exact (not_lt_of_ge (supplier_209027057214463_ge_26755463323451263
        hP E hm hCore hp hrd)) (hhi.trans (by decide))
    · apply hpout
      change p ∈ coreWith209027057214463
      rw [F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp a (hCore ha) hrd had]
      exact ha
  obtain ⟨k, l, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 23)
    (Nat.succ_ne_zero p) hOdd
  exact only_pure_leaf (hP p hp).1 hlo hhi hform

/-- Thus at least one of 223138640494591 and 300475393654783 also divides the balanced number. -/
theorem required_223138640494591_or_300475393654783_of_209027057214463 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith209027057214463 ⊆ P) :
    223138640494591 ∈ P ∨ 300475393654783 ∈ P := by
  obtain ⟨p, hp, _, h | h, _⟩ := least_additional_prime_cases_of_209027057214463 hP E hm he hCore
  · exact Or.inl (h ▸ hp)
  · exact Or.inr (h ▸ hp)

end OMA.Erdos1052Z23With16927And524287
