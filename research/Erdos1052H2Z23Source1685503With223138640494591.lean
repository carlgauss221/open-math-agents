import Erdos1052H2Z23SuppliersAfter150220152141823

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.Erdos1052Z23With16927And194671 (core)
open OMA.Erdos1052Z23BothExtensions (doubleCore)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The core extended by the pure leaf 223138640494591. -/
def coreWith223138640494591 : Finset ℕ := insert 223138640494591 coreWith150220152141823

private def divisor (i j : ℕ) : ℕ :=
  match i, j with
  | 0, 6 => 2
  | 2, 5 => 5
  | 3, 5 => 3
  | 4, 5 => 7
  | 7, 4 => 31
  | 8, 4 => 3
  | 9, 4 => 5
  | 12, 3 => 5
  | 13, 3 => 3
  | 16, 2 => 3
  | 17, 2 => 79
  | 18, 2 => 3
  | 21, 1 => 3
  | 22, 1 => 5
  | 23, 1 => 3
  | 25, 0 => 5
  | 26, 0 => 3
  | 27, 0 => 7
  | _, _ => 0

private def verified (i : Fin 28) (j : Fin 7) : Bool :=
  let p := 1685503 * (2 ^ (i : ℕ) * 23 ^ (j : ℕ)) - 1
  let d := divisor i j
  if 42944070658747 ≤ p ∧ p < 335995125776383 then decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checkedRow (i : Fin 28) : (List.finRange 7).all (verified i) = true := by
  fin_cases i <;> rfl

private theorem checked (i : Fin 28) (j : Fin 7) : verified i j = true :=
  List.all_eq_true.mp (checkedRow i) j (by simp)

private theorem excludes_mixed_cofactor {a : ℕ} (hlo : 1 ≤ a) (hhi : a ≤ 5) :
    ¬ (2 * 1685503 * 16777183 * a - 1).Prime := by
  interval_cases a
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 56555984556097) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 113111969112195) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 83 ∣ 169667953668293) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 379 ∣ 226223938224391) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 282779922780489) (by decide) (by decide)

/-- The pure-leaf alternative also raises the simple suppliers of 1685503 to 335995125776383. -/
theorem supplier_1685503_ge_335995125776383_with_223138640494591 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith223138640494591 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 1685503 ∣ p + 1) : 335995125776383 ≤ p := by
  by_contra! hhi
  have hBase : coreWith150220152141823 ⊆ P :=
    (by decide : coreWith150220152141823 ⊆ coreWith223138640494591).trans hCore
  have hnot : p ∉ coreWith223138640494591 := fun hc =>
    ((by decide : ∀ r ∈ coreWith223138640494591, ¬ 1685503 ∣ r + 1) p hc) hd
  have hlo := extra_prime_ge_42944070658747_of_150220152141823 hP E hBase hp
    (fun h => hnot (Finset.mem_insert_of_mem h))
  obtain ⟨t, ht⟩ := hd
  have htpos : 0 < t := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at ht
  have htmax : t < 199344128 := by
    clear * - ht hhi
    omega
  have hK : ∀ q : ℕ, q.Prime → q ∣ 23 ^ e → q ∈ ({23} : Finset ℕ) :=
    fun _ hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP (by norm_num : Nat.Prime 23) (by decide) E hm
  have hsupply : ∀ r ∈ coreWith223138640494591, r < 199344128 →
      r = 5 ∨ r = 1685503 ∨ r = 16777183 ∨ ∃ q ∈ coreWith223138640494591, r ∣ q + 1 := by
    decide
  have htprimes (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) : r = 23 := by
    by_contra hr23
    have hdr : r ∣ p + 1 := ht ▸ hrd.mul_left _
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdr
    have hrlt := (Nat.le_of_dvd htpos hrd).trans_lt htmax
    have hrc : r ∈ coreWith223138640494591 := by
      by_contra hc
      have hrge := extra_prime_ge_42944070658747_of_150220152141823 hP E hBase hrP
        (fun h => hc (Finset.mem_insert_of_mem h))
      have hrsmall := (Nat.le_of_dvd htpos hrd).trans_lt htmax
      clear * - hrsmall hrge
      omega
    rcases hsupply r hrc hrlt with h5 | hself | rfl | ⟨s, hsc, hsd⟩
    · exact h5no p hp (h5 ▸ hdr)
    · have hsquared : r * r ∣ p + 1 := by
        rw [ht, ← hself]
        exact Nat.mul_dvd_mul_left r hrd
      exact F6 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hsquared
    · have hp2 : 2 ∣ p + 1 := by
        have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
        clear * - ho
        omega
      have ht2 := (Nat.prime_two.dvd_mul.mp (ht ▸ hp2)).resolve_left (by decide : ¬ 2 ∣ 1685503)
      have hb := (by decide : Nat.Coprime 2 16777183).mul_dvd_of_dvd_of_dvd ht2 hrd
      obtain ⟨b, hb⟩ := hb
      have hb0 : 1 ≤ b := by clear * - hb htpos; omega
      have hb5 : b ≤ 5 := by clear * - hb htmax; omega
      have heq : p = 2 * 1685503 * 16777183 * b - 1 := by
        rw [hb] at ht
        clear * - ht
        omega
      exact excludes_mixed_cofactor hb0 hb5 (heq ▸ (hP p hp).1)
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
  have heq := ht.trans (congrArg (1685503 * ·) huv)
  have hcond : 42944070658747 ≤ p ∧ p < 335995125776383 := ⟨hlo, hhi⟩
  let d := divisor i j
  have hdiv : 1 < d ∧ d < p ∧ d ∣ p := by
    apply of_decide_eq_true
    simpa only [verified, i, j, ← heq, Nat.add_sub_cancel, if_pos hcond] using checked i j
  exact Nat.not_prime_of_dvd_of_lt hdiv.2.2 hdiv.1 hdiv.2.1 (hP p hp).1

end OMA.Erdos1052Z23With16927And524287
