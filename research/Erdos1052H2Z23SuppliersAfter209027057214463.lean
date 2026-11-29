import Erdos1052H2Z23SuppliersAfter150220152141823

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.Erdos1052Z23With16927And194671 (core)
open OMA.Erdos1052Z23BothExtensions (doubleCore)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The core extended by the simple supplier of 16777183. -/
def coreWith209027057214463 : Finset ℕ := insert 209027057214463 coreWith150220152141823

/-- Every further simple prime is at least 54048117153749 when 209027057214463 is present. -/
theorem extra_prime_ge_54048117153749_of_209027057214463 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hCore : coreWith209027057214463 ⊆ P) {p : ℕ} (hp : p ∈ P)
    (hout : p ∉ coreWith209027057214463) : 54048117153749 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (54048117153748 : ℚ)) *
      ∏ r ∈ coreWith209027057214463, (1 + 1 / (r : ℚ)) := by
    norm_num [coreWith209027057214463, coreWith150220152141823, coreWith9087613927423, coreWith1168953960703,
      coreWith283904049151, coreWith797372287, core198, extendedCore, core,
      doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num) E hCore hcut p hp hout)

private def target : Fin 2 → ℕ := ![209027057214463, 1685503]
private def factorLimit : Fin 2 → ℕ := ![128, 199344128]
private def upperBound (a : Fin 2) : ℕ := target a * factorLimit a - 1

-- Proper divisors certify every omitted candidate.
private def divisors (a i : ℕ) : Array ℕ :=
  match a, i with
  | 0, 0 => #[2, 2]
  | 0, 1 => #[5, 3]
  | 0, 2 => #[3, 5]
  | 0, 3 => #[2863849]
  | 0, 4 => #[3]
  | 0, 5 => #[5]
  | 0, 6 => #[3]
  | 1, 0 => #[0, 0, 0, 0, 0, 0, 2]
  | 1, 3 => #[0, 0, 0, 0, 0, 3]
  | 1, 4 => #[0, 0, 0, 0, 0, 7]
  | 1, 7 => #[0, 0, 0, 0, 31]
  | 1, 8 => #[0, 0, 0, 0, 3]
  | 1, 9 => #[0, 0, 0, 0, 5]
  | 1, 12 => #[0, 0, 0, 5]
  | 1, 13 => #[0, 0, 0, 3]
  | 1, 16 => #[0, 0, 3]
  | 1, 17 => #[0, 0, 79]
  | 1, 18 => #[0, 0, 3]
  | 1, 21 => #[0, 3]
  | 1, 22 => #[0, 5]
  | 1, 23 => #[0, 3]
  | 1, 25 => #[5]
  | 1, 26 => #[3]
  | 1, 27 => #[7]
  | _, _ => #[]

private def verified (a : Fin 2) (i : Fin 28) (j : Fin 7) : Bool :=
  let p := target a * (2 ^ (i : ℕ) * 23 ^ (j : ℕ)) - 1
  let d := (divisors a i).getD j 0
  if 54048117153749 ≤ p ∧ p < upperBound a then decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def verifiedRow (a : Fin 2) (i : Fin 28) : Bool :=
  (List.finRange 7).all (verified a i)

set_option maxRecDepth 16384 in
private theorem checkedRows (a : Fin 2) (i : Fin 28) : verifiedRow a i = true := by
  fin_cases a <;> fin_cases i <;> rfl

private theorem checked (a : Fin 2) (i : Fin 28) (j : Fin 7) : verified a i j = true :=
  List.all_eq_true.mp (checkedRows a i) j (by simp)

private theorem sieve_supplier {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith209027057214463 ⊆ P)
    (a : Fin 2) {p : ℕ} (hp : p ∈ P) (hd : target a ∣ p + 1)
    : upperBound a ≤ p := by
  by_contra! hhi
  have hnot : p ∉ coreWith209027057214463 := fun hc =>
    ((by decide : ∀ s : Fin 2, ∀ r ∈ coreWith209027057214463, ¬ target s ∣ r + 1) a p hc) hd
  have hlo := extra_prime_ge_54048117153749_of_209027057214463 hP E hCore hp hnot
  obtain ⟨t, ht⟩ := hd
  have htpos : 0 < t := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at ht
  have htlt : t < factorLimit a := by
    have hlt : target a * t < target a * factorLimit a := by
      rw [← ht]
      dsimp [upperBound] at hhi
      clear * - hhi
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  have htmax : t < 199344128 := htlt.trans_le (by fin_cases a <;> decide)
  have hK : ∀ q : ℕ, q.Prime → q ∣ 23 ^ e → q ∈ ({23} : Finset ℕ) :=
    fun _ hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP (by norm_num : Nat.Prime 23) (by decide) E hm
  have hsupply : ∀ s : Fin 2, ∀ r ∈ coreWith209027057214463,
      r < factorLimit s → r = 5 ∨ r = target s ∨ ∃ q ∈ coreWith209027057214463, r ∣ q + 1 := by
    decide
  have htprimes (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) : r = 23 := by
    by_contra hr23
    have hdr : r ∣ p + 1 := ht ▸ hrd.mul_left _
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdr
    have hrlt := (Nat.le_of_dvd htpos hrd).trans_lt htlt
    have hrc : r ∈ coreWith209027057214463 := by
      by_contra hc
      have hrge := extra_prime_ge_54048117153749_of_209027057214463 hP E hCore hrP hc
      have hrsmall := (Nat.le_of_dvd htpos hrd).trans_lt htmax
      clear * - hrsmall hrge
      omega
    rcases hsupply a r hrc hrlt with h5 | hself | ⟨s, hsc, hsd⟩
    · exact h5no p hp (h5 ▸ hdr)
    · have hsquared : r * r ∣ p + 1 := by
        rw [ht, ← hself]
        exact Nat.mul_dvd_mul_left r hrd
      exact F6 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hsquared
    · have hpEq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s (hCore hsc) hdr hsd
      exact hnot (hpEq ▸ hsc)
  obtain ⟨u, v, huv⟩ := two_pow_mul_pow_of_odd_primes_eq (M := t) (z := 23)
    (Nat.ne_of_gt htpos) htprimes
  have h2le := Nat.le_of_dvd htpos (huv ▸ dvd_mul_right (2 ^ u) (23 ^ v))
  have h23le := Nat.le_of_dvd htpos (huv ▸ dvd_mul_left (23 ^ v) (2 ^ u))
  have hu : u < 28 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    clear * - h h2le htmax
    omega
  have hv : v < 7 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hge
    clear * - h h23le htmax
    omega
  let i : Fin 28 := ⟨u, hu⟩
  let j : Fin 7 := ⟨v, hv⟩
  have heq := ht.trans (congrArg (target a * ·) huv)
  have hcond : 54048117153749 ≤ p ∧ p < upperBound a := ⟨hlo, hhi⟩
  let d := (divisors a i).getD j 0
  have hdiv : 1 < d ∧ d < p ∧ d ∣ p := by
    apply of_decide_eq_true
    simpa only [verified, i, j, ← heq, Nat.add_sub_cancel, if_pos hcond] using checked a i j
  exact Nat.not_prime_of_dvd_of_lt hdiv.2.2 hdiv.1 hdiv.2.1 (hP p hp).1

/-- The first possible simple supplier of 209027057214463 is at least 26755463323451263. -/
theorem supplier_209027057214463_ge_26755463323451263 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith209027057214463 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 209027057214463 ∣ p + 1) :
    26755463323451263 ≤ p :=
  sieve_supplier hP E hm hCore 0 hp hd

/-- In this enlarged core, each simple supplier of 1685503 is at least 335995125776383. -/
theorem supplier_1685503_ge_335995125776383_with_209027057214463 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith209027057214463 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 1685503 ∣ p + 1) :
    335995125776383 ≤ p :=
  sieve_supplier hP E hm hCore 1 hp hd

end OMA.Erdos1052Z23With16927And524287
