import Erdos1052H2Z23Required269After209996
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

open private extra_prime_ge_20999695361024 from Erdos1052H2Z23CutoffAndSourcesWith20999695361023

/-- The core with both additional primes in the 20999695361023-minimum branch. -/
def core116895And209996And269 : Finset ℕ := insert 26992683587983 core116895And209996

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
  | 4, 0 => 3
  | 5, 0 => 5
  | 6, 0 => 3
  | _, _ => 0

private def sourceChecked (i : Fin 9) (j : Fin 2) : Bool :=
  let t := 2 ^ (i : ℕ) * 23 ^ (j : ℕ)
  let p := 26992683587983 * t - 1
  let d := sourceDivisor i j
  if t < 128 then decide (1 < d ∧ d < p ∧ d ∣ p) else true

private theorem source_row (i : Fin 9) : (List.finRange 2).all (sourceChecked i) = true := by
  fin_cases i <;> rfl

/-- Every simple source of 26992683587983 in this enlarged core is at least 3455063499261823. -/
theorem supplier_26992683587983_ge_3455063499261823_with_209996 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core116895And209996And269 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 26992683587983 ∣ p + 1) : 3455063499261823 ≤ p := by
  by_contra! hHi
  have hCore116 := (by decide : coreWith1168953960703 ⊆ core116895And209996And269).trans hCore
  have hpOut : p ∉ core116895And209996And269 := fun h =>
    ((by decide : ∀ q ∈ core116895And209996And269, ¬ 26992683587983 ∣ q + 1) p h) hd
  obtain ⟨t, ht⟩ := hd
  have htPos : 0 < t := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at ht
  have htLt : t < 128 := by
    clear * - ht hHi
    omega
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hsources : ∀ r ∈ core116895And209996And269, r < 128 →
      r = 5 ∨ ∃ q ∈ core116895And209996And269, r ∣ q + 1 := by decide
  have hOdd (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) : r = 23 := by
    by_contra hr23
    have hdr : r ∣ p + 1 := ht ▸ hrd.mul_left _
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdr
    have hrSmall := (Nat.le_of_dvd htPos hrd).trans_lt htLt
    have hrCore : r ∈ core116895And209996And269 := by
      by_contra hrOut
      have h := extra_prime_ge_18174082678783_of_1168953960703 hP E hm he heEven hCore116
        hrP (fun hc => hrOut (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)))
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

private def divisor (i j : ℕ) : ℕ :=
  match i, j with
  | 0, 10 => 2
  | 1, 10 => 10082447
  | 4, 9 => 43
  | 5, 9 => 3
  | 9, 8 => 225601
  | 10, 8 => 3
  | 13, 7 => 3
  | 14, 7 => 7
  | 18, 6 => 3
  | 19, 6 => 919
  | 22, 5 => 7
  | 23, 5 => 3
  | 27, 4 => 47
  | 28, 4 => 3
  | 31, 3 => 3
  | 32, 3 => 197
  | 36, 2 => 3
  | 37, 2 => 7
  | 40, 1 => 11
  | 41, 1 => 3
  | 45, 0 => 7
  | 46, 0 => 3
  | _, _ => 0

private def value (i : Fin 47) (j : Fin 11) : ℕ :=
  2 ^ (i : ℕ) * 23 ^ (j : ℕ) - 1

private def checked (i : Fin 47) (j : Fin 11) : Bool :=
  let p := value i j
  let d := divisor i j
  if 20999695361024 ≤ p ∧ p < 83998781444089 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checked_row (i : Fin 47) :
    (List.finRange 11).all (checked i) = true := by
  fin_cases i <;> rfl

private theorem checked_no_prime {p : ℕ} (hp : p.Prime)
    (hlo : 20999695361024 ≤ p) (hhi : p < 83998781444089)
    (hform : ∃ k l : ℕ, p + 1 = 2 ^ k * 23 ^ l) :
    False := by
  obtain ⟨k, l, hform⟩ := hform
  have h2le := Nat.le_of_dvd (Nat.succ_pos p) (hform ▸
    (dvd_mul_right (2 ^ k) (23 ^ l)))
  have h23le := Nat.le_of_dvd (Nat.succ_pos p) (hform ▸
    (dvd_mul_left (23 ^ l) (2 ^ k)))
  have hk : k < 47 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    clear * - h h2le hhi
    omega
  have hl : l < 11 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hge
    clear * - h h23le hhi
    omega
  let i : Fin 47 := ⟨k, hk⟩
  let j : Fin 11 := ⟨l, hl⟩
  have hcell := List.all_eq_true.mp (checked_row i) j (by simp)
  have hcond : 20999695361024 ≤ p ∧ p < 83998781444089 := ⟨hlo, hhi⟩
  have hd : 1 < divisor i j ∧ divisor i j < p ∧ divisor i j ∣ p := by
    apply of_decide_eq_true
    simpa only [checked, value, i, j, ← hform, Nat.add_sub_cancel, if_pos hcond] using hcell
  exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1 hp

private theorem raise_extra_cutoff {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core116895And209996And269 ⊆ P)
    (h181 : 18174082678783 ∉ P) {L U : ℕ}
    (hFar : ∀ q ∈ P, q ∉ core116895And209996And269 → L ≤ q)
    (hUL : U < 2 * L) (hU : U ≤ 83998781444089)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core116895And209996And269) : U ≤ p := by
  by_contra! hLt
  have hhi : p < 83998781444089 := hLt.trans_le hU
  have hC209 := (by decide : core116895And209996 ⊆ core116895And209996And269).trans hCore
  have hlo := extra_prime_ge_20999695361024 hP E hm he heEven hC209 h181 hp
    (fun h => hout (Finset.mem_insert_of_mem h))
  have hCore116 := (by decide : coreWith1168953960703 ⊆ core116895And209996And269).trans hCore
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
  have hsupplied : ∀ r ∈ core116895And209996And269,
      r = 5 ∨ r = 26992683587983 ∨ r = 16927 ∨ r = 16777183 ∨ r = 797372287 ∨
      r = 283904049151 ∨ r = 1168953960703 ∨ r = 20999695361023 ∨
      ∃ s ∈ core116895And209996And269, r ∣ s + 1 := by decide
  have hOdd (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ p + 1) : r = 23 := by
    by_cases hr23 : r = 23
    · exact hr23
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hrd
    have hrC : r ∈ core116895And209996And269 := by
      by_contra hnot
      have hrlo := hFar r hrP hnot
      have hrle := twice_le r hr hr2 hrd
      clear * - hrle hrlo hLt hUL
      omega
    rcases hsupplied r hrC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨s, hsC, hsd⟩
    · exact (h5no p hp hrd).elim
    · have hc := supplier_26992683587983_ge_3455063499261823_with_209996 hP E hm he heEven hCore hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_16927_gap_of_1168953960703 hP E hm he heEven hCore116 hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_16777183_ge_104507354603887_with_797372287 hP E hm heEven
        ((by decide : coreWith797372287 ⊆ core116895And209996And269).trans hCore) hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_797372287_ge_300475393654783 hP E hm
        ((by decide : core198 ⊆ core116895And209996And269).trans hCore) (hCore (by decide)) hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_283904049151_ge_307579375617800191 hP E hm
        ((by decide : coreWith283904049151 ⊆ core116895And209996And269).trans hCore) hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_1168953960703_ge_2394017711519743 hP E hm hCore116 hp hrd
      clear * - hc hhi
      omega
    · have hc := supplier_20999695361023_ge_7727887892856463 hP E hm he heEven hC209 hp hrd
      clear * - hc hhi
      omega
    · exact (hout ((F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s
        (hCore hsC) hrd hsd) ▸ hsC)).elim
  exact checked_no_prime (hP p hp).1 hlo hhi
    (two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 23) (Nat.succ_ne_zero p) hOdd)

/-- With both additional primes, further simple primes are at least 83998781444089. -/
theorem extra_prime_ge_83998781444089_of_116895_and_209996_and_269 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core116895And209996And269 ⊆ P)
    (h181 : 18174082678783 ∉ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core116895And209996And269) : 83998781444089 ≤ p := by
  have hC209 := (by decide : core116895And209996 ⊆ core116895And209996And269).trans hCore
  have hFirst (q : ℕ) (hq : q ∈ P) (hOut : q ∉ core116895And209996And269) : 20999695361024 ≤ q :=
    extra_prime_ge_20999695361024 hP E hm he heEven hC209 h181 hq
      (fun h => hOut (Finset.mem_insert_of_mem h))
  have hSecond (q : ℕ) (hq : q ∈ P) (hOut : q ∉ core116895And209996And269) : 41999390722045 ≤ q :=
    raise_extra_cutoff hP E hm he heEven hCore h181 hFirst (by decide) (by decide) hq hOut
  exact raise_extra_cutoff hP E hm he heEven hCore h181 hSecond (by decide) (by decide) hp hout

end OMA.Erdos1052Z23With16927And524287
