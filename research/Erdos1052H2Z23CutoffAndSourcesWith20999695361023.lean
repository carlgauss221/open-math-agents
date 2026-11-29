import Erdos1052H2Z23CloseLargestMinimum269

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The core in the 20999695361023-minimum branch after 1168953960703. -/
def core116895And209996 : Finset ℕ :=
  insert 20999695361023 coreWith1168953960703

-- Proper divisors for the excluded entries.
private def divisor (i j : ℕ) : ℕ :=
  match i, j with
  | 0, 10 => 2
  | 4, 9 => 43
  | 9, 8 => 225601
  | 13, 7 => 3
  | 18, 6 => 3
  | 22, 5 => 7
  | 27, 4 => 47
  | 31, 3 => 3
  | 36, 2 => 3
  | 40, 1 => 11
  | 45, 0 => 7
  | _, _ => 0

private def value (i : Fin 46) (j : Fin 11) : ℕ :=
  2 ^ (i : ℕ) * 23 ^ (j : ℕ) - 1

private def checked (i : Fin 46) (j : Fin 11) : Bool :=
  let p := value i j
  let d := divisor i j
  if 20999695361024 ≤ p ∧ p < 41999390722045 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checked_row (i : Fin 46) :
    (List.finRange 11).all (checked i) = true := by
  fin_cases i <;> rfl

private theorem checked_no_prime {p : ℕ} (hp : p.Prime)
    (hlo : 20999695361024 ≤ p) (hhi : p < 41999390722045)
    (hform : ∃ k l : ℕ, p + 1 = 2 ^ k * 23 ^ l) :
    False := by
  obtain ⟨k, l, hform⟩ := hform
  have h2le := Nat.le_of_dvd (Nat.succ_pos p) (hform ▸
    (dvd_mul_right (2 ^ k) (23 ^ l)))
  have h23le := Nat.le_of_dvd (Nat.succ_pos p) (hform ▸
    (dvd_mul_left (23 ^ l) (2 ^ k)))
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
  have hcell := List.all_eq_true.mp (checked_row i) j (by simp)
  have hcond : 20999695361024 ≤ p ∧ p < 41999390722045 := ⟨hlo, hhi⟩
  have hd : 1 < divisor i j ∧ divisor i j < p ∧ divisor i j ∣ p := by
    apply of_decide_eq_true
    simpa only [checked, value, i, j, ← hform, Nat.add_sub_cancel, if_pos hcond] using hcell
  exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1 hp

/-- With both earlier small sources absent, every simple source of 138657247
is at least 150220152141823. -/
theorem supplier_138657247_ge_150220152141823_of_116895_without_181_and_269 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (heEven : 2 ∣ e) (hCore : coreWith1168953960703 ⊆ P)
    (h181 : 18174082678783 ∉ P) (h269 : 26992683587983 ∉ P)
    {p : ℕ} (hp : p ∈ P) (hd : 138657247 ∣ p + 1) : 150220152141823 ≤ p := by
  rcases supplier_138657247_cases_with_283904049151 hP E hm heEven
      ((by decide : coreWith283904049151 ⊆ coreWith1168953960703).trans hCore) hp hd with h | h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact (h181 hp).elim
    · exact (h269 hp).elim
    · decide
    · decide
  · exact (by decide : 150220152141823 ≤ 38451664291238017).trans h

private theorem extra_prime_ge_20999695361024 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core116895And209996 ⊆ P)
    (h181 : 18174082678783 ∉ P) {p : ℕ} (hp : p ∈ P) (hout : p ∉ core116895And209996) :
    20999695361024 ≤ p := by
  have hCore116 := (by decide : coreWith1168953960703 ⊆ core116895And209996).trans hCore
  obtain ⟨q, hq, _, hCases, hMin⟩ :=
    least_additional_prime_two_cases_of_1168953960703 hP E hm he heEven hCore116
  have hqeq := hCases.resolve_left (fun h => h181 (h ▸ hq))
  have hlo := hMin p hp (fun h => hout (Finset.mem_insert_of_mem h))
  have hne : p ≠ 20999695361023 := fun h => hout (h ▸ Finset.mem_insert_self _ _)
  omega

/-- If 20999695361023 is the least new prime and 26992683587983 is absent, the next simple prime is at least 41999390722045. -/
theorem extra_prime_ge_41999390722045_of_116895_and_209996 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core116895And209996 ⊆ P)
    (h181 : 18174082678783 ∉ P) (h269 : 26992683587983 ∉ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core116895And209996) : 41999390722045 ≤ p := by
  by_contra! hhi
  have hlo := extra_prime_ge_20999695361024 hP E hm he heEven hCore h181 hp hout
  have hCore116 := (by decide : coreWith1168953960703 ⊆ core116895And209996).trans hCore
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
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hsupplied : ∀ r ∈ core116895And209996,
      r = 5 ∨ r = 138657247 ∨ r = 16927 ∨ r = 16777183 ∨ r = 797372287 ∨
      r = 283904049151 ∨ r = 1168953960703 ∨ r = 20999695361023 ∨
      ∃ s ∈ core116895And209996, r ∣ s + 1 := by decide
  have hOdd (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ p + 1) : r = 23 := by
    by_cases hr23 : r = 23
    · exact hr23
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hrd
    have hrC : r ∈ core116895And209996 := by
      by_contra hnot
      have hrlo := extra_prime_ge_20999695361024 hP E hm he heEven hCore h181 hrP hnot
      have hrle := twice_le r hr hr2 hrd
      clear * - hrle hrlo hhi
      omega
    rcases hsupplied r hrC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨s, hsC, hsd⟩
    · exact (h5no p hp hrd).elim
    · have hc := supplier_138657247_ge_150220152141823_of_116895_without_181_and_269
        hP E hm heEven hCore116 h181 h269 hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_16927_gap_of_1168953960703 hP E hm he heEven hCore116 hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_16777183_ge_104507354603887_with_797372287 hP E hm heEven
        ((by decide : coreWith797372287 ⊆ core116895And209996).trans hCore) hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_797372287_ge_300475393654783 hP E hm
        ((by decide : core198 ⊆ core116895And209996).trans hCore) (hCore (by decide)) hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_283904049151_ge_307579375617800191 hP E hm
        ((by decide : coreWith283904049151 ⊆ core116895And209996).trans hCore) hp hrd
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
  exact checked_no_prime (hP p hp).1 hlo hhi
    (two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 23) (Nat.succ_ne_zero p) hOdd)

-- A proper divisor for each possible small cofactor in the source sieve.
private def sourceDivisor (i j : ℕ) : ℕ :=
  match i, j with
  | 0, 0 => 2
  | 0, 1 => 2
  | 1, 0 => 5
  | 1, 1 => 3
  | 2, 0 => 3
  | 2, 1 => 5
  | 3, 0 => 7
  | 3, 1 => 3
  | 4, 0 => 3
  | 5, 0 => 5
  | 6, 0 => 3
  | 7, 0 => 3463
  | 8, 0 => 3
  | _, _ => 0

private def sourceChecked (i : Fin 9) (j : Fin 2) : Bool :=
  let t := 2 ^ (i : ℕ) * 23 ^ (j : ℕ)
  let p := 20999695361023 * t - 1
  let d := sourceDivisor i j
  if t < 368 then decide (1 < d ∧ d < p ∧ d ∣ p) else true

private theorem source_row (i : Fin 9) : (List.finRange 2).all (sourceChecked i) = true := by
  fin_cases i <;> rfl

/-- Every simple source of 20999695361023 in this enlarged core is at least 7727887892856463. -/
theorem supplier_20999695361023_ge_7727887892856463 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core116895And209996 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 20999695361023 ∣ p + 1) : 7727887892856463 ≤ p := by
  by_contra! hHi
  have hCore116 := (by decide : coreWith1168953960703 ⊆ core116895And209996).trans hCore
  have hpOut : p ∉ core116895And209996 := fun h =>
    ((by decide : ∀ q ∈ core116895And209996, ¬ 20999695361023 ∣ q + 1) p h) hd
  obtain ⟨t, ht⟩ := hd
  have htPos : 0 < t := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at ht
  have htLt : t < 368 := by
    clear * - ht hHi
    omega
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hsources : ∀ r ∈ core116895And209996, r < 368 →
      r = 5 ∨ ∃ q ∈ core116895And209996, r ∣ q + 1 := by decide
  have hOdd (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) : r = 23 := by
    by_contra hr23
    have hdr : r ∣ p + 1 := ht ▸ hrd.mul_left _
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdr
    have hrSmall := (Nat.le_of_dvd htPos hrd).trans_lt htLt
    have hrCore : r ∈ core116895And209996 := by
      by_contra hrOut
      have h := extra_prime_ge_18174082678783_of_1168953960703 hP E hm he heEven hCore116
        hrP (fun hc => hrOut (Finset.mem_insert_of_mem hc))
      clear * - h hrSmall
      omega
    rcases hsources r hrCore hrSmall with rfl | ⟨q,hq,hqd⟩
    · exact h5no p hp hdr
    · exact hpOut ((F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp q (hCore hq) hdr hqd) ▸ hq)
  obtain ⟨k, l, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (M := t) (z := 23) (Nat.ne_of_gt htPos) hOdd
  have h2le := Nat.le_of_dvd htPos (hform ▸ dvd_mul_right (2 ^ k) (23 ^ l))
  have h23le := Nat.le_of_dvd htPos (hform ▸ dvd_mul_left (23 ^ l) (2 ^ k))
  have hk : k < 9 := by
    by_contra! hge
    have hb := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    clear * - hb h2le htLt
    omega
  have hl : l < 2 := by
    by_contra! hge
    have hb := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hge
    clear * - hb h23le htLt
    omega
  let i : Fin 9 := ⟨k, hk⟩
  let j : Fin 2 := ⟨l, hl⟩
  have hc := List.all_eq_true.mp (source_row i) j (by simp)
  let d := sourceDivisor i j
  have hDiv : 1 < d ∧ d < p ∧ d ∣ p := by
    apply of_decide_eq_true
    simpa only [sourceChecked, i, j, ← hform, ← ht, Nat.add_sub_cancel, if_pos htLt] using hc
  exact Nat.not_prime_of_dvd_of_lt hDiv.2.2 hDiv.1 hDiv.2.1 (hP p hp).1

end OMA.Erdos1052Z23With16927And524287
