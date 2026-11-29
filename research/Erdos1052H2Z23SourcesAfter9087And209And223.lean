import Erdos1052H2Z23Required223After9087And209

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The core with 9087613927423 followed by both forced simple primes. -/
def core9087And209And223 : Finset ℕ :=
  insert 223138640494591 core9087613927423And209

/-- In the enlarged core, all other simple primes are at least 300475393654783. -/
theorem extra_prime_ge_300475393654783_of_9087_and_209_and_223 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core9087And209And223 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core9087And209And223) : 300475393654783 ≤ p := by
  by_contra! hlt
  have hCore209 := (by decide : core9087613927423And209 ⊆ core9087And209And223).trans hCore
  rcases small_extra_prime_cases_of_9087613927423_and_209 hP E hm he heEven hCore209
      hp (fun h => hout (Finset.mem_insert_of_mem h)) (hlt.trans (by decide)) with rfl | rfl | rfl
  · exact hout (by decide)
  · omega
  · omega

/-- Adding the 223138640494591 leaf forces every simple source of 1685503
past 335995125776382. -/
theorem supplier_1685503_ge_335995125776383_of_9087_and_209_and_223 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core9087And209And223 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 1685503 ∣ p + 1) : 335995125776383 ≤ p := by
  by_contra! hlt
  have hout : p ∉ core9087And209And223 := fun hc =>
    ((by decide : ∀ r ∈ core9087And209And223, ¬ 1685503 ∣ r + 1) p hc) hd
  have hLo := extra_prime_ge_300475393654783_of_9087_and_209_and_223 hP E hm he heEven hCore hp hout
  have hCore209 := (by decide : core9087613927423And209 ⊆ core9087And209And223).trans hCore
  rcases small_extra_prime_cases_of_9087613927423_and_209 hP E hm he heEven hCore209
      hp (fun h => hout (Finset.mem_insert_of_mem h)) (hlt.trans (by decide)) with rfl | rfl | rfl
  · omega
  · exact (by decide : ¬ 1685503 ∣ 300475393654783 + 1) hd
  · omega

private def target (a : Fin 2) : ℕ := ![209027057214463, 223138640494591] a
private def factorLimit (a : Fin 2) : ℕ := ![128, 5888] a
private def upperBound (a : Fin 2) : ℕ := target a * factorLimit a - 1

-- Proper divisors for the excluded numbers target * 2^i * 23^j - 1.
private def divisor (a i j : ℕ) : ℕ :=
  match a, i, j with
  | 0, 0, 0 => 2
  | 0, 0, 1 => 2
  | 0, 1, 0 => 5
  | 0, 1, 1 => 3
  | 0, 2, 0 => 3
  | 0, 2, 1 => 5
  | 0, 3, 0 => 2863849
  | 0, 4, 0 => 3
  | 0, 5, 0 => 5
  | 0, 6, 0 => 3
  | 1, 0, 0 => 2
  | 1, 0, 1 => 2
  | 1, 0, 2 => 2
  | 1, 1, 0 => 19
  | 1, 1, 1 => 3
  | 1, 1, 2 => 17
  | 1, 2, 0 => 3
  | 1, 2, 1 => 167
  | 1, 2, 2 => 3
  | 1, 3, 0 => 37
  | 1, 3, 1 => 3
  | 1, 3, 2 => 587
  | 1, 4, 0 => 3
  | 1, 4, 1 => 743
  | 1, 5, 0 => 151
  | 1, 5, 1 => 3
  | 1, 6, 0 => 3
  | 1, 6, 1 => 215708089
  | 1, 7, 0 => 11
  | 1, 7, 1 => 3
  | 1, 8, 0 => 3
  | 1, 9, 0 => 59
  | 1, 10, 0 => 3
  | 1, 11, 0 => 83
  | 1, 12, 0 => 3
  | _, _, _ => 0

private def verified (a : Fin 2) (i : Fin 13) (j : Fin 3) : Bool :=
  let t := 2 ^ (i : ℕ) * 23 ^ (j : ℕ)
  let p := target a * t - 1
  let d := divisor a i j
  if t < factorLimit a then decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checked_row (a : Fin 2) (i : Fin 13) : (List.finRange 3).all (verified a i) = true := by
  fin_cases a <;> fin_cases i <;> rfl

private theorem sieve_supplier {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core9087And209And223 ⊆ P)
    (a : Fin 2) {p : ℕ} (hp : p ∈ P) (hd : target a ∣ p + 1) : upperBound a ≤ p := by
  by_contra! hhi
  have hpout : p ∉ core9087And209And223 := fun hc =>
    ((by decide : ∀ s : Fin 2, ∀ r ∈ core9087And209And223, ¬ target s ∣ r + 1) a p hc) hd
  obtain ⟨t, ht⟩ := hd
  have htPos : 0 < t := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at ht
  have htLt : t < factorLimit a := by
    apply Nat.lt_of_mul_lt_mul_left (a := target a)
    rw [← ht]
    dsimp [upperBound] at hhi
    clear * - hhi
    omega
  have htMax : t < 5888 := htLt.trans_le (by fin_cases a <;> decide)
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ q : ℕ, q.Prime → q ∣ 23 ^ e → q ∈ ({23} : Finset ℕ) :=
    fun _ hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hsource : ∀ r ∈ core9087And209And223, r < 5888 →
      r = 5 ∨ ∃ q ∈ core9087And209And223, r ∣ q + 1 := by decide
  have hOdd (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) : r = 23 := by
    by_contra hr23
    have hdr : r ∣ p + 1 := ht ▸ hrd.mul_left _
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdr
    have hrSmall := (Nat.le_of_dvd htPos hrd).trans_lt htMax
    have hrCore : r ∈ core9087And209And223 := by
      by_contra hrout
      have hb := extra_prime_ge_300475393654783_of_9087_and_209_and_223 hP E hm he heEven hCore hrP hrout
      clear * - hb hrSmall
      omega
    rcases hsource r hrCore hrSmall with rfl | ⟨q, hq, hqd⟩
    · exact h5no p hp hdr
    · exact hpout ((F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp q
        (hCore hq) hdr hqd) ▸ hq)
  obtain ⟨k, l, hk⟩ := two_pow_mul_pow_of_odd_primes_eq (M := t) (z := 23) (Nat.ne_of_gt htPos) hOdd
  have h2le := Nat.le_of_dvd htPos (hk ▸ dvd_mul_right (2 ^ k) (23 ^ l))
  have h23le := Nat.le_of_dvd htPos (hk ▸ dvd_mul_left (23 ^ l) (2 ^ k))
  have hkLt : k < 13 := by
    by_contra! hge
    have hb := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    clear * - hb h2le htMax
    omega
  have hlLt : l < 3 := by
    by_contra! hge
    have hb := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hge
    clear * - hb h23le htMax
    omega
  let i : Fin 13 := ⟨k, hkLt⟩
  let j : Fin 3 := ⟨l, hlLt⟩
  have hc := List.all_eq_true.mp (checked_row a i) j (by simp)
  let d := divisor a i j
  have hd' : 1 < d ∧ d < p ∧ d ∣ p := by
    apply of_decide_eq_true
    simpa only [verified, i, j, ← hk, ← ht, Nat.add_sub_cancel, if_pos htLt] using hc
  exact Nat.not_prime_of_dvd_of_lt hd'.2.2 hd'.1 hd'.2.1 (hP p hp).1

/-- A simple source of 209027057214463 is at least 26755463323451263
in the core with both forced primes and without requiring 150220152141823. -/
theorem supplier_209027057214463_ge_26755463323451263_with_9087_and_223 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core9087And209And223 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 209027057214463 ∣ p + 1) : 26755463323451263 ≤ p :=
  sieve_supplier hP E hm he heEven hCore 0 hp hd

/-- A simple source of 223138640494591 is at least 1313840315232151807
in the core with both forced primes and without requiring 150220152141823. -/
theorem supplier_223138640494591_ge_1313840315232151807_with_9087_and_209 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core9087And209And223 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 223138640494591 ∣ p + 1) : 1313840315232151807 ≤ p :=
  sieve_supplier hP E hm he heEven hCore 1 hp hd

end OMA.Erdos1052Z23With16927And524287
