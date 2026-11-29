import Erdos1052H2Z23Source9087613927423
import Erdos1052H2Z23Source797372287

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.Erdos1052Z23With16927And194671 (core)
open OMA.Erdos1052Z23BothExtensions (doubleCore)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The core extended by the simple supplier of 138657247. -/
def coreWith150220152141823 : Finset ℕ := insert 150220152141823 coreWith9087613927423

/-- Every further simple prime is at least 42944070658747 when 150220152141823 is present. -/
theorem extra_prime_ge_42944070658747_of_150220152141823 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith150220152141823 ⊆ P) {p : ℕ} (hp : p ∈ P)
    (hout : p ∉ coreWith150220152141823) : 42944070658747 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (42944070658746 : ℚ)) *
      ∏ r ∈ coreWith150220152141823, (1 + 1 / (r : ℚ)) := by
    norm_num [coreWith150220152141823, coreWith9087613927423, coreWith1168953960703,
      coreWith283904049151, coreWith797372287, core198, extendedCore, core,
      doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num) E hCore hcut p hp hout)

private def target : Fin 2 → ℕ := ![150220152141823, 797372287]
private def lowerBound : Fin 2 → ℕ := ![42944070658747, 300475393654783]
private def exception : Fin 2 → ℕ := ![0, 300475393654783]
private def upperBound (a : Fin 2) : ℕ := target a * 1048576 - 1

-- Proper divisors certify every omitted candidate.
private def divisors (a i : ℕ) : Array ℕ :=
  match a, i with
  | 0, 0 => #[2, 2, 2, 2, 2]
  | 0, 1 => #[5, 3, 7, 3, 5]
  | 0, 2 => #[3, 5, 3, 1259]
  | 0, 3 => #[7, 3, 5, 3]
  | 0, 4 => #[3, 13, 3, 5]
  | 0, 5 => #[5, 3, 701, 3]
  | 0, 6 => #[3, 5, 3, 7]
  | 0, 7 => #[79, 3, 5]
  | 0, 8 => #[3, 7, 3]
  | 0, 9 => #[5, 3, 1021]
  | 0, 10 => #[3, 5, 3]
  | 0, 11 => #[89, 3]
  | 0, 12 => #[3, 627859]
  | 0, 13 => #[5, 3]
  | 0, 14 => #[3, 5]
  | 0, 15 => #[7, 3]
  | 0, 16 => #[3]
  | 0, 17 => #[5]
  | 0, 18 => #[3]
  | 0, 19 => #[122654647]
  | 1, 1 => #[0, 0, 0, 0, 37]
  | 1, 5 => #[0, 0, 0, 3]
  | 1, 6 => #[0, 0, 0, 5]
  | 1, 10 => #[0, 0, 3]
  | 1, 15 => #[0, 3]
  | 1, 19 => #[5]
  | _, _ => #[]

private def verified (a : Fin 2) (i : Fin 20) (j : Fin 5) : Bool :=
  let p := target a * (2 ^ (i : ℕ) * 23 ^ (j : ℕ)) - 1
  let d := (divisors a i).getD j 0
  if lowerBound a ≤ p ∧ p < upperBound a ∧ p ≠ exception a then decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checked (a : Fin 2) (i : Fin 20) (j : Fin 5) : verified a i j = true := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> rfl

private theorem sieve_supplier {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith150220152141823 ⊆ P)
    (a : Fin 2) {p : ℕ} (hp : p ∈ P) (hd : target a ∣ p + 1)
    (hlo : lowerBound a ≤ p) : p = exception a ∨ upperBound a ≤ p := by
  by_contra! hb
  have hnot : p ∉ coreWith150220152141823 := fun hc =>
    ((by decide : ∀ s : Fin 2, ∀ r ∈ coreWith150220152141823, ¬ target s ∣ r + 1) a p hc) hd
  obtain ⟨t, ht⟩ := hd
  have htpos : 0 < t := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at ht
  have htlt : t < 1048576 := by
    have hlt : target a * t < target a * 1048576 := by
      rw [← ht]
      have hhi := hb.2
      dsimp [upperBound] at hhi
      clear * - hhi
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hK : ∀ q : ℕ, q.Prime → q ∣ 23 ^ e → q ∈ ({23} : Finset ℕ) :=
    fun _ hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP (by norm_num : Nat.Prime 23) (by decide) E hm
  have hsupply : ∀ r ∈ coreWith150220152141823,
      r < 1048576 → r = 5 ∨ ∃ s ∈ coreWith150220152141823, r ∣ s + 1 := by decide
  have htprimes (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) : r = 23 := by
    by_contra hr23
    have hdr : r ∣ p + 1 := ht ▸ hrd.mul_left _
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdr
    have hrlt := (Nat.le_of_dvd htpos hrd).trans_lt htlt
    have hrc : r ∈ coreWith150220152141823 := by
      by_contra hc
      have hrge := extra_prime_ge_42944070658747_of_150220152141823 hP E hCore hrP hc
      clear * - hrlt hrge
      omega
    rcases hsupply r hrc hrlt with h5 | ⟨s, hsc, hsd⟩
    · exact h5no p hp (h5 ▸ hdr)
    · have hpEq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s (hCore hsc) hdr hsd
      exact hnot (hpEq ▸ hsc)
  obtain ⟨u, v, huv⟩ := two_pow_mul_pow_of_odd_primes_eq (M := t) (z := 23)
    (Nat.ne_of_gt htpos) htprimes
  have h2le := Nat.le_of_dvd htpos (huv ▸ dvd_mul_right (2 ^ u) (23 ^ v))
  have h23le := Nat.le_of_dvd htpos (huv ▸ dvd_mul_left (23 ^ v) (2 ^ u))
  have hu : u < 20 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    clear * - h h2le htlt
    omega
  have hv : v < 5 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hge
    clear * - h h23le htlt
    omega
  let i : Fin 20 := ⟨u, hu⟩
  let j : Fin 5 := ⟨v, hv⟩
  have heq := ht.trans (congrArg (target a * ·) huv)
  have hcond : lowerBound a ≤ p ∧ p < upperBound a ∧ p ≠ exception a := ⟨hlo, hb.2, hb.1⟩
  let d := (divisors a i).getD j 0
  have hdiv : 1 < d ∧ d < p ∧ d ∣ p := by
    apply of_decide_eq_true
    simpa only [verified, i, j, ← heq, Nat.add_sub_cancel, if_pos hcond] using checked a i j
  exact Nat.not_prime_of_dvd_of_lt hdiv.2.2 hdiv.1 hdiv.2.1 (hP p hp).1

/-- Each simple supplier of 150220152141823 is at least 157517246252264194047. -/
theorem supplier_150220152141823_ge_157517246252264194047 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith150220152141823 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 150220152141823 ∣ p + 1) : 157517246252264194047 ≤ p := by
  have hnot : p ∉ coreWith150220152141823 := fun hc =>
    ((by decide : ∀ r ∈ coreWith150220152141823, ¬ 150220152141823 ∣ r + 1) p hc) hd
  have hlo := extra_prime_ge_42944070658747_of_150220152141823 hP E hCore hp hnot
  rcases sieve_supplier hP E hm hCore 0 hp hd hlo with h | h
  · exfalso
    exact (hP p hp).1.ne_zero h
  · exact h

/-- The next supplier of 797372287 after 300475393654783 is at least 836105443213311. -/
theorem supplier_797372287_gap_with_150220152141823 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith150220152141823 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 797372287 ∣ p + 1) :
    p = 300475393654783 ∨ 836105443213311 ≤ p := by
  have hCore198 : core198 ⊆ P := (by decide : core198 ⊆ coreWith150220152141823).trans hCore
  have h797 : 797372287 ∈ P := hCore (by decide)
  have hlo := supplier_797372287_ge_300475393654783 hP E hm hCore198 h797 hp hd
  exact sieve_supplier hP E hm hCore 1 hp hd hlo

end OMA.Erdos1052Z23With16927And524287
