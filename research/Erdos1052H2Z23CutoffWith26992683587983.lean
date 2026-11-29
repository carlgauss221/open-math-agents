import Erdos1052H2Z23Source16927After116895

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The core in the largest-minimum branch after 1168953960703. -/
def core116895And269 : Finset ℕ :=
  insert 26992683587983 coreWith1168953960703

private def cofactor (a : Fin 2) : ℕ := ![1, 1685503] a

-- Proper divisors for the excluded entries.
private def divisor (i j a : ℕ) : ℕ :=
  match i, j, a with
  | 0, 10, 0 => 2
  | 2, 5, 1 => 5
  | 4, 9, 0 => 43
  | 6, 4, 1 => 3
  | 9, 8, 0 => 225601
  | 11, 3, 1 => 3
  | 13, 7, 0 => 3
  | 15, 2, 1 => 5
  | 18, 6, 0 => 3
  | 20, 1, 1 => 7
  | 22, 5, 0 => 7
  | 24, 0, 1 => 3
  | 27, 4, 0 => 47
  | 32, 3, 0 => 197
  | 36, 2, 0 => 3
  | 41, 1, 0 => 3
  | 45, 0, 0 => 7
  | _, _, _ => 0

private def value (i : Fin 46) (j : Fin 11) (a : Fin 2) : ℕ :=
  2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactor a - 1

private def checked (i : Fin 46) (j : Fin 11) (a : Fin 2) : Bool :=
  let p := value i j a
  let d := divisor i j a
  if 26992683587984 ≤ p ∧ p < 53985367175965 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checked_row (i : Fin 46) :
    (List.finRange 11).all (fun j => (List.finRange 2).all (checked i j)) = true := by
  fin_cases i <;> rfl

private theorem checked_no_prime {p : ℕ} (hp : p.Prime)
    (hlo : 26992683587984 ≤ p) (hhi : p < 53985367175965)
    (hform : ∃ k l : ℕ, ∃ a : Fin 2, p + 1 = 2 ^ k * 23 ^ l * cofactor a) :
    False := by
  obtain ⟨k, l, a, hform⟩ := hform
  have h2le := Nat.le_of_dvd (Nat.succ_pos p) (hform ▸
    ((dvd_mul_right (2 ^ k) (23 ^ l)).trans (dvd_mul_right _ (cofactor a))))
  have h23le := Nat.le_of_dvd (Nat.succ_pos p) (hform ▸
    ((dvd_mul_left (23 ^ l) (2 ^ k)).trans (dvd_mul_right _ (cofactor a))))
  have hk : k < 46 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    clear * - h h2le hhi
    omega
  have hl : l < 11 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hge
    clear * - h h23le hhi
    omega
  let i : Fin 46 := ⟨k, hk⟩
  let j : Fin 11 := ⟨l, hl⟩
  have hcell := List.all_eq_true.mp ((List.all_eq_true.mp (checked_row i)) j (by simp)) a (by simp)
  have hcond : 26992683587984 ≤ p ∧ p < 53985367175965 := ⟨hlo, hhi⟩
  have hd : 1 < divisor i j a ∧ divisor i j a < p ∧ divisor i j a ∣ p := by
    apply of_decide_eq_true
    simpa only [checked, value, i, j, ← hform, Nat.add_sub_cancel, if_pos hcond] using hcell
  exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1 hp

private theorem extra_prime_ge_26992683587984 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core116895And269 ⊆ P)
    (h209 : 20999695361023 ∉ P) {p : ℕ} (hp : p ∈ P) (hout : p ∉ core116895And269) :
    26992683587984 ≤ p := by
  have hCore116 := (by decide : coreWith1168953960703 ⊆ core116895And269).trans hCore
  have h181 : 18174082678783 ∉ P := fun h =>
    incompatible_18174082678783_and_26992683587983 hP E hCore116 h (hCore (by decide))
  obtain ⟨q, hq, _, hCases, hMin⟩ :=
    least_additional_prime_three_cases_of_1168953960703 hP E hm he heEven hCore116
  have hqeq := (hCases.resolve_left (fun h => h181 (h ▸ hq))).resolve_left (fun h => h209 (h ▸ hq))
  have hlo := hMin p hp (fun h => hout (Finset.mem_insert_of_mem h))
  have hne : p ≠ 26992683587983 := fun h => hout (h ▸ Finset.mem_insert_self _ _)
  omega

/-- If 26992683587983 is the least new prime, the next simple prime is at least 53985367175965. -/
theorem extra_prime_ge_53985367175965_of_116895_and_269 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core116895And269 ⊆ P)
    (h209 : 20999695361023 ∉ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core116895And269) : 53985367175965 ≤ p := by
  by_contra! hhi
  have hlo := extra_prime_ge_26992683587984 hP E hm he heEven hCore h209 hp hout
  have hCore116 := (by decide : coreWith1168953960703 ⊆ core116895And269).trans hCore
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
  have hsupplied : ∀ r ∈ core116895And269,
      r = 5 ∨ r = 1685503 ∨ r = 16927 ∨ r = 16777183 ∨ r = 797372287 ∨
      r = 283904049151 ∨ r = 1168953960703 ∨ r = 26992683587983 ∨
      ∃ s ∈ core116895And269, r ∣ s + 1 := by decide
  have hOdd (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ p + 1) : r = 23 ∨ r = 1685503 := by
    by_cases hr23 : r = 23
    · exact Or.inl hr23
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hrd
    have hrC : r ∈ core116895And269 := by
      by_contra hnot
      have hrlo := extra_prime_ge_26992683587984 hP E hm he heEven hCore h209 hrP hnot
      have hrle := twice_le r hr hr2 hrd
      clear * - hrle hrlo hhi
      omega
    rcases hsupplied r hrC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨s, hsC, hsd⟩
    · exact (h5no p hp hrd).elim
    · exact Or.inr rfl
    · have hc := supplier_16927_gap_of_1168953960703 hP E hm he heEven hCore116 hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_16777183_ge_104507354603887_with_797372287 hP E hm heEven
        ((by decide : coreWith797372287 ⊆ core116895And269).trans hCore) hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_797372287_ge_300475393654783 hP E hm
        ((by decide : core198 ⊆ core116895And269).trans hCore) (hCore (by decide)) hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_283904049151_ge_307579375617800191 hP E hm
        ((by decide : coreWith283904049151 ⊆ core116895And269).trans hCore) hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_1168953960703_ge_2394017711519743 hP E hm hCore116 hp hrd
      clear * - hc hhi
      omega
    · have hc := twice_le _ hr hr2 hrd
      clear * - hc hhi
      omega
    · exact (hout ((F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s
        (hCore hsC) hrd hsd) ▸ hsC)).elim
  have hForm : ∃ k l : ℕ, ∃ a : Fin 2, p + 1 = 2 ^ k * 23 ^ l * cofactor a := by
    by_cases h168 : 1685503 ∣ p + 1
    · obtain ⟨t, ht⟩ := h168
      have htPos : t ≠ 0 := by
        intro h
        simp [h] at ht
      have hPure (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) : r = 23 := by
        rcases hOdd r hr hr2 (ht ▸ hrd.mul_left _) with h | rfl
        · exact h
        · have hsquare : (1685503 : ℕ) * 1685503 ∣ p + 1 := by
            rw [ht]
            exact Nat.mul_dvd_mul_left _ hrd
          exact (F6 1685503 hr hr2 (by decide) p hp hsquare).elim
      obtain ⟨k, l, hk⟩ := two_pow_mul_pow_of_odd_primes_eq (M := t) (z := 23) htPos hPure
      refine ⟨k, l, 1, ?_⟩
      rw [ht, hk, show cofactor 1 = 1685503 from rfl]
      ac_rfl
    · obtain ⟨k, l, hk⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 23)
        (Nat.succ_ne_zero p) (fun r hr hr2 hrd =>
          (hOdd r hr hr2 hrd).resolve_right (fun h => h168 (h ▸ hrd)))
      exact ⟨k, l, 0, by simpa [cofactor] using hk⟩
  exact checked_no_prime (hP p hp).1 hlo hhi hForm

end OMA.Erdos1052Z23With16927And524287
