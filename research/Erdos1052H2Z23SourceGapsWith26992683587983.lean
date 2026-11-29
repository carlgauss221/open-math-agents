import Erdos1052H2Z23CutoffWith26992683587983

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private def target (a : Fin 2) : ℕ := ![1685503, 26992683587983] a
private def factorLimit (a : Fin 2) : ℕ := ![62003660, 128] a
private def upperBound (a : Fin 2) : ℕ := ![104507354603887, 3455063499261823] a

-- Proper divisors for the excluded numbers target * 2^i * 23^j - 1.
private def divisor (a i j : ℕ) : ℕ :=
  match a, i, j with
  | 0, 3, 5 => 3
  | 0, 7, 4 => 31
  | 0, 12, 3 => 5
  | 0, 16, 2 => 3
  | 0, 21, 1 => 3
  | 0, 25, 0 => 5
  | 1, 0, 1 => 2
  | 1, 1, 0 => 5
  | 1, 1, 1 => 3
  | 1, 2, 0 => 3
  | 1, 2, 1 => 5
  | 1, 3, 0 => 7
  | 1, 4, 0 => 3
  | 1, 5, 0 => 5
  | 1, 6, 0 => 3
  | _, _, _ => 0

private def verified (a : Fin 2) (i : Fin 26) (j : Fin 6) : Bool :=
  let t := 2 ^ (i : ℕ) * 23 ^ (j : ℕ)
  let p := target a * t - 1
  let d := divisor a i j
  if 53985367175965 ≤ p ∧ p < upperBound a then decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checked_row (a : Fin 2) (i : Fin 26) : (List.finRange 6).all (verified a i) = true := by
  fin_cases a <;> fin_cases i <;> rfl

private theorem sieve_supplier {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core116895And269 ⊆ P)
    (h209 : 20999695361023 ∉ P) (a : Fin 2) {p : ℕ} (hp : p ∈ P) (hd : target a ∣ p + 1) : upperBound a ≤ p := by
  by_contra! hhi
  have hpout : p ∉ core116895And269 := fun hc =>
    ((by decide : ∀ s : Fin 2, ∀ r ∈ core116895And269, ¬ target s ∣ r + 1) a p hc) hd
  have hlo := extra_prime_ge_53985367175965_of_116895_and_269 hP E hm he heEven hCore h209 hp hpout
  have hCore116 := (by decide : coreWith1168953960703 ⊆ core116895And269).trans hCore
  obtain ⟨t, ht⟩ := hd
  have htPos : 0 < t := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at ht
  have htLt : t < factorLimit a := by
    apply Nat.lt_of_mul_lt_mul_left (a := target a)
    rw [← ht]
    have hb : upperBound a < target a * factorLimit a := by fin_cases a <;> decide
    exact (show p + 1 ≤ upperBound a by omega).trans_lt hb
  have htMax : t < 62003660 := htLt.trans_le (by fin_cases a <;> decide)
  have target_zero_of_large {r : ℕ} (hr : 128 ≤ r) (hrd : r ∣ t) : a = 0 := by
    have hrt := Nat.le_of_dvd htPos hrd
    fin_cases a
    · rfl
    · have ht128 : t < 128 := htLt
      clear * - hrt ht128 hr
      omega
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ q : ℕ, q.Prime → q ∣ 23 ^ e → q ∈ ({23} : Finset ℕ) :=
    fun _ hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hsource : ∀ r ∈ core116895And269, r < 62003660 →
      r = 5 ∨ r = 16927 ∨ r = 1685503 ∨ r = 16777183 ∨ ∃ q ∈ core116895And269, r ∣ q + 1 := by decide
  have hOdd (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) : r = 23 := by
    by_contra hr23
    have hdr : r ∣ p + 1 := ht ▸ hrd.mul_left _
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdr
    have hrSmall := (Nat.le_of_dvd htPos hrd).trans_lt htMax
    have hrCore : r ∈ core116895And269 := by
      by_contra hrout
      have hb := extra_prime_ge_53985367175965_of_116895_and_269 hP E hm he heEven hCore h209 hrP hrout
      clear * - hb hrSmall
      omega
    rcases hsource r hrCore hrSmall with rfl | rfl | rfl | rfl | ⟨q, hq, hqd⟩
    · exact h5no p hp hdr
    · have ha := target_zero_of_large (by decide : 128 ≤ 16927) hrd
      have hHi : p < 104507354603887 := show p < upperBound 0 from ha ▸ hhi
      have hgap := supplier_16927_gap_of_1168953960703 hP E hm he heEven hCore116 hp hdr
      clear * - hHi hgap
      omega
    · have ha := target_zero_of_large (by decide : 128 ≤ 1685503) hrd
      have hte : p + 1 = 1685503 * t := by
        exact (show p + 1 = target 0 * t from ha ▸ ht)
      have hsquare : 1685503 * 1685503 ∣ p + 1 := by
        rw [hte]
        exact Nat.mul_dvd_mul_left _ hrd
      exact F6 1685503 hr hr2 (by decide) p hp hsquare
    · have ha := target_zero_of_large (by decide : 128 ≤ 16777183) hrd
      have hHi : p < 104507354603887 := show p < upperBound 0 from ha ▸ hhi
      have hb := supplier_16777183_ge_104507354603887_with_797372287 hP E hm heEven
        ((by decide : coreWith797372287 ⊆ core116895And269).trans hCore) hp hdr
      exact (not_lt_of_ge hb) hHi
    · exact hpout ((F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp q
        (hCore hq) hdr hqd) ▸ hq)
  obtain ⟨k, l, hk⟩ := two_pow_mul_pow_of_odd_primes_eq (M := t) (z := 23) (Nat.ne_of_gt htPos) hOdd
  have h2le := Nat.le_of_dvd htPos (hk ▸ dvd_mul_right (2 ^ k) (23 ^ l))
  have h23le := Nat.le_of_dvd htPos (hk ▸ dvd_mul_left (23 ^ l) (2 ^ k))
  have hkLt : k < 26 := by
    by_contra! hge
    have hb := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    clear * - hb h2le htMax
    omega
  have hlLt : l < 6 := by
    by_contra! hge
    have hb := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hge
    clear * - hb h23le htMax
    omega
  let i : Fin 26 := ⟨k, hkLt⟩
  let j : Fin 6 := ⟨l, hlLt⟩
  have hc := List.all_eq_true.mp (checked_row a i) j (by simp)
  let d := divisor a i j
  have hcond : 53985367175965 ≤ p ∧ p < upperBound a := ⟨hlo, hhi⟩
  have hd' : 1 < d ∧ d < p ∧ d ∣ p := by
    apply of_decide_eq_true
    simpa only [verified, i, j, ← hk, ← ht, Nat.add_sub_cancel, if_pos hcond] using hc
  exact Nat.not_prime_of_dvd_of_lt hd'.2.2 hd'.1 hd'.2.1 (hP p hp).1

/-- A simple source of 1685503 is at least 104507354603887 in the largest-minimum branch. -/
theorem supplier_1685503_ge_104507354603887_of_116895_and_269 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core116895And269 ⊆ P)
    (h209 : 20999695361023 ∉ P) {p : ℕ} (hp : p ∈ P) (hd : 1685503 ∣ p + 1) : 104507354603887 ≤ p :=
  sieve_supplier hP E hm he heEven hCore h209 0 hp hd

/-- A simple source of 26992683587983 is at least 3455063499261823. -/
theorem supplier_26992683587983_ge_3455063499261823 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : core116895And269 ⊆ P)
    (h209 : 20999695361023 ∉ P) {p : ℕ} (hp : p ∈ P) (hd : 26992683587983 ∣ p + 1) : 3455063499261823 ≤ p :=
  sieve_supplier hP E hm he heEven hCore h209 1 hp hd

/-- Outside the shared-source case, every simple source of 16777183 is at least 209027057214463. -/
theorem supplier_16777183_ge_209027057214463_without_shared {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (heEven : 2 ∣ e) (hCore : coreWith797372287 ⊆ P)
    (hShared : 104507354603887 ∉ P) {p : ℕ} (hp : p ∈ P) (hd : 16777183 ∣ p + 1) :
    209027057214463 ≤ p := by
  rcases supplier_16777183_cases_with_797372287 hP E hm heEven hCore hp hd with h | h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact (hShared hp).elim
    · rfl
    · decide
  · exact (by decide : 209027057214463 ≤ 4652556014390401).trans h

end OMA.Erdos1052Z23With16927And524287
