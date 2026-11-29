import Erdos1052H2Z23After300475393654783With223Without209Balance

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

-- For each omitted value 2^i * 23^j - 1 in the interval, record a proper divisor.
private def divisor (i j : ℕ) : ℕ :=
  match i, j with
  | 3, 10 => 17
  | 12, 8 => 3
  | 21, 6 => 7
  | 30, 4 => 3
  | _, _ => 0

private def verified (i : Fin 49) (j : Fin 11) : Bool :=
  let p := 2 ^ (i : ℕ) * 23 ^ (j : ℕ) - 1
  let d := divisor i j
  if 300475393654784 ≤ p ∧ p < 335995125776384 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checked_row (i : Fin 49) : (List.finRange 11).all (verified i) = true := by
  fin_cases i <;> rfl

private theorem no_pure_leaf {p k l : ℕ} (hp : p.Prime) (hlo : 300475393654784 ≤ p)
    (hhi : p < 335995125776384) (hform : p + 1 = 2 ^ k * 23 ^ l) :
    False := by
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
  have hcond : 300475393654784 ≤ p ∧ p < 335995125776384 :=
    ⟨hlo, hhi⟩
  have hd : 1 < divisor i j ∧ divisor i j < p ∧ divisor i j ∣ p := by
    apply of_decide_eq_true
    simpa only [verified, i, j, ← hform, Nat.add_sub_cancel, if_pos hcond] using hcell
  exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1 hp

/-- The least simple prime outside the core with 300475393654783 is 335995125776383 in this branch. -/
theorem least_additional_prime_eq_335995125776383_with_300475393654783_without_209027057214463 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : coreWith300475393654783 ⊆ P)
    (h209 : 209027057214463 ∉ P) :
    ∃ p ∈ P, p ∉ coreWith300475393654783 ∧ p = 335995125776383 ∧
      ∀ q ∈ P, q ∉ coreWith300475393654783 → p ≤ q := by
  classical
  let R := P.filter (fun p => p ∉ coreWith300475393654783)
  obtain ⟨q, hq, hout, hqhi⟩ :=
    exists_additional_prime_below_335995125776384_of_300475393654783_with_223_without_209
      hP E hm he heEven hCore h209
  have hne : R.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hout⟩⟩
  let p := R.min' hne
  obtain ⟨hp, hpout⟩ := Finset.mem_filter.mp (Finset.min'_mem R hne)
  have hmin : ∀ r ∈ P, r ∉ coreWith300475393654783 → p ≤ r :=
    fun r hr hrout => Finset.min'_le R r (Finset.mem_filter.mpr ⟨hr, hrout⟩)
  have hhi := (hmin q hq hout).trans_lt hqhi
  have hCore150 : coreWith150220152141823 ⊆ P :=
    (by decide : coreWith150220152141823 ⊆ coreWith300475393654783).trans hCore
  have hCore223 : coreWith223138640494591 ⊆ P :=
    (by decide : coreWith223138640494591 ⊆ coreWith300475393654783).trans hCore
  obtain ⟨q₀, _, _, hq₀, hmin₀⟩ :=
    least_additional_prime_eq_300475393654783_without_209027057214463 hP E hm he heEven hCore223 h209
  have hpOld : p ∉ coreWith223138640494591 := fun h => hpout (Finset.mem_insert_of_mem h)
  have hpLower : 300475393654783 ≤ p := by
    rw [← hq₀]
    exact hmin₀ p hp hpOld
  have hpNe : p ≠ 300475393654783 := fun h =>
    hpout (show p ∈ coreWith300475393654783 by rw [h]; decide)
  have hlo : 300475393654784 ≤ p := by
    clear * - hpLower hpNe
    omega
  refine ⟨p, hp, hpout, ?_, hmin⟩
  by_cases h168 : 1685503 ∣ p + 1
  · have hpBound := supplier_1685503_ge_335995125776383_with_223138640494591
      hP E hm hCore223 hp h168
    clear * - hhi hpBound
    omega
  exfalso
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
    (by decide : coreWith283904049151 ⊆ coreWith300475393654783).trans hCore
  have hCore1168 : coreWith1168953960703 ⊆ P :=
    (by decide : coreWith1168953960703 ⊆ coreWith300475393654783).trans hCore
  have hCore9087 : coreWith9087613927423 ⊆ P :=
    (by decide : coreWith9087613927423 ⊆ coreWith300475393654783).trans hCore
  have hsupplied : ∀ r ∈ coreWith300475393654783,
      r = 5 ∨ r = 1685503 ∨ r = 300475393654783 ∨ r = 283904049151 ∨ r = 1168953960703 ∨
      r = 9087613927423 ∨ r = 150220152141823 ∨ r = 223138640494591 ∨ r = 16777183 ∨
      ∃ s ∈ coreWith300475393654783, r ∣ s + 1 := by decide
  have hOdd (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ p + 1) : r = 23 := by
    by_contra hr23
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hrd
    have hrC : r ∈ coreWith300475393654783 := by
      by_contra hrout
      have hpr := hmin r hrP hrout
      have hcop := (Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm
      have hBound := Nat.le_of_dvd (Nat.succ_pos p) (hcop.mul_dvd_of_dvd_of_dvd hp2 hrd)
      clear * - hlo hpr hBound
      omega
    rcases hsupplied r hrC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨a, ha, had⟩
    · exact h5no p hp hrd
    · exact h168 hrd
    · have hcop : Nat.Coprime 2 300475393654783 := by decide
      have hBound := Nat.le_of_dvd (Nat.succ_pos p) (hcop.mul_dvd_of_dvd_of_dvd hp2 hrd)
      clear * - hBound hhi
      omega
    · exact (not_lt_of_ge (supplier_283904049151_ge_307579375617800191
        hP E hm hCore283 hp hrd)) (hhi.trans (by decide))
    · exact (not_lt_of_ge (supplier_1168953960703_ge_2394017711519743
        hP E hm hCore1168 hp hrd)) (hhi.trans (by decide))
    · exact (not_lt_of_ge (supplier_9087613927423_ge_18611433323362303
        hP E hm hCore9087 hp hrd)) (hhi.trans (by decide))
    · exact (not_lt_of_ge (supplier_150220152141823_ge_157517246252264194047
        hP E hm hCore150 hp hrd)) (hhi.trans (by decide))
    · have hcop : Nat.Coprime 2 223138640494591 := by decide
      have hBound := Nat.le_of_dvd (Nat.succ_pos p) (hcop.mul_dvd_of_dvd_of_dvd hp2 hrd)
      clear * - hBound hhi
      omega
    · exact (not_lt_of_ge (supplier_16777183_ge_1727739269788303_without_209027057214463
        hP E hm heEven hCore223 h209 hp hrd)) (hhi.trans (by decide))
    · apply hpout
      change p ∈ coreWith300475393654783
      rw [F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp a (hCore ha) hrd had]
      exact ha
  obtain ⟨k, l, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 23)
    (Nat.succ_ne_zero p) hOdd
  exact no_pure_leaf (hP p hp).1 hlo hhi hform

/-- This branch consequently contains the simple supplier 335995125776383 of 1685503. -/
theorem required_335995125776383_with_223138640494591_without_209027057214463
    {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : coreWith223138640494591 ⊆ P)
    (h209 : 209027057214463 ∉ P) :
    335995125776383 ∈ P := by
  have h300 := required_300475393654783_with_223138640494591_without_209027057214463
    hP E hm he heEven hCore h209
  have hCore300 : coreWith300475393654783 ⊆ P := Finset.insert_subset h300 hCore
  obtain ⟨p, hp, _, rfl, _⟩ :=
    least_additional_prime_eq_335995125776383_with_300475393654783_without_209027057214463
      hP E hm he heEven hCore300 h209
  exact hp

/-- The pure-leaf alternative 223138640494591 requires 209027057214463. -/
theorem required_209027057214463_of_223138640494591
    {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : coreWith223138640494591 ⊆ P) :
    209027057214463 ∈ P := by
  by_contra h209
  have h300 := required_300475393654783_with_223138640494591_without_209027057214463
    hP E hm he heEven hCore h209
  have hCore300 : coreWith300475393654783 ⊆ P := Finset.insert_subset h300 hCore
  obtain ⟨p, hp, hout, hne, hlt⟩ :=
    exists_other_additional_prime_below_335995125776384_of_300475393654783_with_223_without_209
      hP E hm he heEven hCore300 h209
  obtain ⟨q, _, _, hq, hmin⟩ :=
    least_additional_prime_eq_335995125776383_with_300475393654783_without_209027057214463
      hP E hm he heEven hCore300 h209
  have hlo : 335995125776383 ≤ p := hq ▸ hmin p hp hout
  clear * - hlo hlt hne
  omega

/-- Thus the core with 150220152141823 requires 209027057214463 or 300475393654783. -/
theorem required_209027057214463_or_300475393654783_of_150220152141823
    {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : coreWith150220152141823 ⊆ P) :
    209027057214463 ∈ P ∨ 300475393654783 ∈ P := by
  obtain ⟨p, hp, _, hcases, _⟩ := least_additional_prime_cases_of_150220152141823 hP E hm he heEven hCore
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl hp
  · exact Or.inl (required_209027057214463_of_223138640494591
      hP E hm he heEven (Finset.insert_subset hp hCore))
  · exact Or.inr hp

end OMA.Erdos1052Z23With16927And524287
