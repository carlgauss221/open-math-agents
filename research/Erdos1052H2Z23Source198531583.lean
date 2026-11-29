import Erdos1052H2Z23After198531583Cutoff

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23Suppliers (has_supplier_of_mod_four_three)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

-- The arithmetic certificate supplies a proper divisor for every value in the interval.
private def divisor (i : Fin 13) (j : Fin 3) : ℕ :=
  (![![0, 2, 2], ![0, 3, 1741], ![0, 5, 3], ![157, 3, 5], ![3, 463, 0], ![5, 3, 0], ![3, 5, 0], ![11, 3, 0], ![3, 0, 0], ![5, 0, 0], ![3, 0, 0], ![61, 0, 0], ![3, 0, 0]] : Fin 13 → Fin 3 → ℕ) i j

private def verified (i : Fin 13) (j : Fin 3) : Bool :=
  let p := 198531583 * (2 ^ (i : ℕ) * 23 ^ (j : ℕ)) - 1
  let d := divisor i j
  if 794510191 ≤ p ∧ p < 1168953960703 then decide (1 < d ∧ d < p ∧ d ∣ p) else true

private theorem checked (i : Fin 13) (j : Fin 3) : verified i j = true := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem no_small_supplier {p : ℕ} (i : Fin 13) (j : Fin 3)
    (heq : p + 1 = 198531583 * (2 ^ (i : ℕ) * 23 ^ (j : ℕ)))
    (hlo : 794510191 ≤ p) (hhi : p < 1168953960703) : ¬ p.Prime := by
  have h := checked i j
  have htest : 794510191 ≤ p ∧ p < 1168953960703 := ⟨hlo, hhi⟩
  have hd : 1 < divisor i j ∧ divisor i j < p ∧ divisor i j ∣ p := by
    apply of_decide_eq_true
    simpa only [verified, ← heq, Nat.add_sub_cancel, if_pos htest] using h
  exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1

private theorem prime_support_23 {e : ℕ} :
    ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
  fun _ hr hd => Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hd))

/-- Every simple supplier of 198531583 is at least 1168953960703. -/
theorem supplier_198531583_ge_1168953960703 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hC : core198 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 198531583 ∣ p + 1) :
    1168953960703 ≤ p := by
  by_contra! hhi
  have hpc : p ∉ core198 := fun h =>
    ((by decide : ∀ r ∈ core198, ¬ 198531583 ∣ r + 1) p h) hd
  have hlo := extra_prime_ge_794510191_of_198531583 hP E hC hp hpc
  obtain ⟨t, ht⟩ := hd
  have htpos : 0 < t := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at ht
  have htlt : t < 5888 := by
    clear * - hhi ht
    omega
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP prime_support_23 E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP (by norm_num : Nat.Prime 23) (by decide) E hm
  have hsupply : ∀ r ∈ core198, r < 5888 → r = 5 ∨ ∃ s ∈ core198, r ∣ s + 1 := by
    decide
  have htprimes (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) : r = 23 := by
    by_contra hr23
    have hdr : r ∣ p + 1 := ht ▸ hrd.mul_left _
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdr
    have hrlt := (Nat.le_of_dvd htpos hrd).trans_lt htlt
    have hrc : r ∈ core198 := by
      by_contra hc
      have hrge := extra_prime_ge_794510191_of_198531583 hP E hC hrP hc
      clear * - hrlt hrge
      omega
    rcases hsupply r hrc hrlt with h5 | ⟨s, hsc, hsd⟩
    · exact h5no p hp (h5 ▸ hdr)
    · have hpEq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s (hC hsc) hdr hsd
      exact hpc (hpEq ▸ hsc)
  obtain ⟨a, b, hab⟩ := two_pow_mul_pow_of_odd_primes_eq (M := t) (z := 23)
    (Nat.ne_of_gt htpos) htprimes
  have h2le := Nat.le_of_dvd htpos (hab ▸ dvd_mul_right (2 ^ a) (23 ^ b))
  have h23le := Nat.le_of_dvd htpos (hab ▸ dvd_mul_left (23 ^ b) (2 ^ a))
  have ha : a < 13 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    clear * - h h2le htlt
    omega
  have hb : b < 3 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hge
    clear * - h h23le htlt
    omega
  exact no_small_supplier ⟨a, ha⟩ ⟨b, hb⟩ (ht.trans (congrArg (198531583 * ·) hab))
    hlo hhi (hP p hp).1

/-- For even e, the simple supplier of 198531583 exists and is unique. -/
theorem unique_supplier_of_198531583 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : core198 ⊆ P) :
    ∃! p, p ∈ P ∧ 198531583 ∣ p + 1 ∧ 1168953960703 ≤ p := by
  have hmEven : 2 ∣ m := by
    clear * - hm
    omega
  have h198 : 198531583 ∈ P := hC (by decide)
  obtain ⟨p, hp, hd⟩ := has_supplier_of_mod_four_three hP E hmEven he h198 (by decide)
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP prime_support_23 E
  refine ⟨p, ⟨hp, hd, supplier_198531583_ge_1168953960703 hP E hm hC hp hd⟩, ?_⟩
  intro q hq
  exact F3 198531583 (hP _ h198).1 (by decide) (by decide) q hq.1 p hp hq.2.1 hd

end OMA.Erdos1052Z23With16927And524287
