import Erdos1052H2Z23SuppliersAfter150220152141823

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23Suppliers (has_supplier_of_mod_four_three)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private def target : Fin 2 → ℕ := ![223138640494591, 300475393654783]
private def factorLimit : Fin 2 → ℕ := ![5888, 1048576]
private def upperBound (a : Fin 2) : ℕ := target a * factorLimit a - 1
private def enlargedCore (a : Fin 2) : Finset ℕ := insert (target a) coreWith150220152141823

-- Proper divisors certify every omitted candidate.
private def divisors (a i : ℕ) : Array ℕ :=
  match a, i with
  | 0, 0 => #[2, 2, 2]
  | 0, 1 => #[19, 3, 17]
  | 0, 2 => #[3, 167, 3]
  | 0, 3 => #[37, 3, 587]
  | 0, 4 => #[3, 743]
  | 0, 5 => #[151, 3]
  | 0, 6 => #[3, 215708089]
  | 0, 7 => #[11, 3]
  | 0, 8 => #[3]
  | 0, 9 => #[59]
  | 0, 10 => #[3]
  | 0, 11 => #[83]
  | 0, 12 => #[3]
  | 1, 0 => #[2, 2, 2, 2, 2]
  | 1, 1 => #[5, 3, 11, 3, 5]
  | 1, 2 => #[3, 5, 3, 278651]
  | 1, 3 => #[106031, 3, 5, 3]
  | 1, 4 => #[3, 149, 3, 5]
  | 1, 5 => #[5, 3, 7, 3]
  | 1, 6 => #[3, 5, 3, 83]
  | 1, 7 => #[7, 3, 5]
  | 1, 8 => #[3, 37, 3]
  | 1, 9 => #[5, 3, 1083517]
  | 1, 10 => #[3, 5, 3]
  | 1, 11 => #[11, 3]
  | 1, 12 => #[3, 7]
  | 1, 13 => #[5, 3]
  | 1, 14 => #[3, 5]
  | 1, 15 => #[50386849, 3]
  | 1, 16 => #[3]
  | 1, 17 => #[5]
  | 1, 18 => #[3]
  | 1, 19 => #[7]
  | _, _ => #[]

private def verified (a : Fin 2) (i : Fin 20) (j : Fin 5) : Bool :=
  let p := target a * (2 ^ (i : ℕ) * 23 ^ (j : ℕ)) - 1
  let d := (divisors a i).getD j 0
  if 200000000000000 ≤ p ∧ p < upperBound a then decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def verifiedRow (a : Fin 2) (i : Fin 20) : Bool :=
  (List.finRange 5).all (verified a i)

set_option maxRecDepth 16384 in
private theorem checkedRows (a : Fin 2) (i : Fin 20) : verifiedRow a i = true := by
  fin_cases a <;> fin_cases i <;> rfl

private theorem checked (a : Fin 2) (i : Fin 20) (j : Fin 5) : verified a i j = true :=
  List.all_eq_true.mp (checkedRows a i) j (by simp)

private theorem sieve_supplier {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (a : Fin 2) (hCore : enlargedCore a ⊆ P) {p : ℕ} (hp : p ∈ P) (hd : target a ∣ p + 1)
    : upperBound a ≤ p := by
  by_contra! hhi
  have hnot : p ∉ enlargedCore a := fun hc =>
    ((by decide : ∀ s : Fin 2, ∀ r ∈ enlargedCore s, ¬ target s ∣ r + 1) a p hc) hd
  have htarget := Nat.le_of_dvd (Nat.succ_pos p) hd
  have htlo : 200000000000001 ≤ target a := by fin_cases a <;> decide
  have hlo : 200000000000000 ≤ p := by
    clear * - htarget htlo
    omega
  have hBase : coreWith150220152141823 ⊆ P :=
    fun _ hr => hCore (Finset.mem_insert_of_mem hr)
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
  have htmax : t < 1048576 := htlt.trans_le (by fin_cases a <;> decide)
  have hK : ∀ q : ℕ, q.Prime → q ∣ 23 ^ e → q ∈ ({23} : Finset ℕ) :=
    fun _ hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP (by norm_num : Nat.Prime 23) (by decide) E hm
  have hsupply : ∀ s : Fin 2, ∀ r ∈ enlargedCore s,
      r < factorLimit s → r = 5 ∨ ∃ q ∈ enlargedCore s, r ∣ q + 1 := by decide
  have htprimes (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) : r = 23 := by
    by_contra hr23
    have hdr : r ∣ p + 1 := ht ▸ hrd.mul_left _
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdr
    have hrlt := (Nat.le_of_dvd htpos hrd).trans_lt htlt
    have hrc : r ∈ enlargedCore a := by
      by_contra hc
      have hout : r ∉ coreWith150220152141823 := fun h => hc (Finset.mem_insert_of_mem h)
      have hrge := extra_prime_ge_42944070658747_of_150220152141823 hP E hBase hrP hout
      have hrsmall := (Nat.le_of_dvd htpos hrd).trans_lt htmax
      clear * - hrsmall hrge
      omega
    rcases hsupply a r hrc hrlt with h5 | ⟨s, hsc, hsd⟩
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
    clear * - h h2le htmax
    omega
  have hv : v < 5 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hge
    clear * - h h23le htmax
    omega
  let i : Fin 20 := ⟨u, hu⟩
  let j : Fin 5 := ⟨v, hv⟩
  have heq := ht.trans (congrArg (target a * ·) huv)
  have hcond : 200000000000000 ≤ p ∧ p < upperBound a := ⟨hlo, hhi⟩
  let d := (divisors a i).getD j 0
  have hdiv : 1 < d ∧ d < p ∧ d ∣ p := by
    apply of_decide_eq_true
    simpa only [verified, i, j, ← heq, Nat.add_sub_cancel, if_pos hcond] using checked a i j
  exact Nat.not_prime_of_dvd_of_lt hdiv.2.2 hdiv.1 hdiv.2.1 (hP p hp).1

private theorem unique_supplier {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (a : Fin 2) (hCore : enlargedCore a ⊆ P) :
    ∃! p, p ∈ P ∧ target a ∣ p + 1 ∧ upperBound a ≤ p := by
  have hmEven : 2 ∣ m := by
    clear * - hm
    omega
  have htP : target a ∈ P := hCore (Finset.mem_insert_self _ _)
  have htmod : target a % 4 = 3 := by fin_cases a <;> decide
  obtain ⟨p, hp, hd⟩ := has_supplier_of_mod_four_three hP E hmEven he htP htmod
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hrd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  refine ⟨p, ⟨hp, hd, sieve_supplier hP E hm a hCore hp hd⟩, ?_⟩
  intro q hq
  have ht2 : target a ≠ 2 := by fin_cases a <;> decide
  have ht23 : target a ∉ ({23} : Finset ℕ) := by fin_cases a <;> decide
  exact F3 _ (hP _ htP).1 ht2 ht23 q hq.1 p hp hq.2.1 hd

/-- Under even e, the simple supplier of 223138640494591 is unique and at least 1313840315232151807. -/
theorem unique_supplier_of_223138640494591_with_150220152141823 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hCore : insert 223138640494591 coreWith150220152141823 ⊆ P) :
    ∃! p, p ∈ P ∧ 223138640494591 ∣ p + 1 ∧ 1313840315232151807 ≤ p :=
  unique_supplier hP E hm he 0 hCore

/-- Under even e, the simple supplier of 300475393654783 is unique and at least 315071286376957739007. -/
theorem unique_supplier_of_300475393654783_with_150220152141823 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hCore : insert 300475393654783 coreWith150220152141823 ⊆ P) :
    ∃! p, p ∈ P ∧ 300475393654783 ∣ p + 1 ∧ 315071286376957739007 ≤ p :=
  unique_supplier hP E hm he 1 hCore

end OMA.Erdos1052Z23With16927And524287
