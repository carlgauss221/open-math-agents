import Erdos1052H2Z23SuppliersAfter209027057214463
import Erdos1052H2Z23AlternateSuppliersAfter150220152141823

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The core containing 209027057214463 and 300475393654783. -/
def coreWith209027057214463And300475393654783 : Finset ℕ :=
  insert 300475393654783 coreWith209027057214463

private def cofactor : Fin 2 → ℕ := ![1, 1685503]

-- A proper divisor for every candidate in the interval.
private def divisors (i : ℕ) : Array ℕ :=
  match i with
  | 0 => #[2, 2, 2, 2, 2, 0, 2, 0, 2, 0, 2]
  | 1 => #[5, 7, 3, 0, 11, 0, 3, 0, 5, 0, 3]
  | 2 => #[3, 3, 5, 0, 3, 0, 278651, 0, 3, 0, 5]
  | 3 => #[106031, 67, 3, 0, 5, 0, 3, 0, 7, 0, 3]
  | 4 => #[3, 3, 149, 0, 3, 0, 5, 0, 3]
  | 5 => #[5, 0, 3, 0, 7, 0, 3, 0, 5]
  | 6 => #[3, 0, 5, 0, 3, 0, 83, 0, 3]
  | 7 => #[7, 0, 3, 0, 5, 0, 3, 0, 719]
  | 8 => #[3, 0, 37, 0, 3, 0, 5]
  | 9 => #[5, 0, 3, 0, 1083517, 0, 3]
  | 10 => #[3, 0, 5, 0, 3, 0, 7]
  | 11 => #[11, 0, 3, 0, 5, 0, 3]
  | 12 => #[3, 0, 7, 0, 3, 0, 5]
  | 13 => #[5, 0, 3, 0, 3457]
  | 14 => #[3, 0, 5, 0, 3]
  | 15 => #[50386849, 0, 3, 0, 5]
  | 16 => #[3, 0, 539347, 0, 3]
  | 17 => #[5, 0, 3]
  | 18 => #[3, 0, 5]
  | 19 => #[7, 0, 3]
  | 20 => #[3, 0, 19]
  | 21 => #[5, 0, 3]
  | 22 => #[3]
  | 23 => #[37]
  | 24 => #[3]
  | 25 => #[5]
  | _ => #[]

private def checkedCell (i : Fin 28) (j : Fin 7) (r : Fin 2) : Bool :=
  let p := 300475393654783 * (2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactor r) - 1
  let d := (divisors i).getD ((j : ℕ) * 2 + (r : ℕ)) 0
  if 300475393654782 ≤ p ∧ p < 16206469677802166747167 then decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (i : Fin 28) : Bool :=
  (List.finRange 7).all (fun j => (List.finRange 2).all (checkedCell i j))

set_option maxRecDepth 16384 in
private theorem checked_rows (i : Fin 28) : checkedRow i = true := by
  fin_cases i <;> rfl

/-- In the core containing both 209027057214463 and 300475393654783, every simple supplier of
    300475393654783 is at least 16206469677802166747167. -/
theorem supplier_300475393654783_ge_16206469677802166747167_with_209_and_300 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hCore : coreWith209027057214463And300475393654783 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 300475393654783 ∣ p + 1) :
    16206469677802166747167 ≤ p := by
  by_contra! hhi
  have hBase : coreWith150220152141823 ⊆ P :=
    (by decide : coreWith150220152141823 ⊆ coreWith209027057214463And300475393654783).trans hCore
  have hlo : 300475393654782 ≤ p := by
    have h := Nat.le_of_dvd (Nat.succ_pos p) hd
    omega
  have hpout : p ∉ coreWith209027057214463And300475393654783 := fun hc =>
    ((by decide : ∀ r ∈ coreWith209027057214463And300475393654783, ¬ 300475393654783 ∣ r + 1) p hc) hd
  obtain ⟨t, ht⟩ := hd
  have htpos : 0 < t := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at ht
  have htlt : t < 53936096 := by
    clear * - ht hhi
    omega
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hrd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, _⟩ := setup5 hP (by norm_num : Nat.Prime 23) (by decide) E hm
  have hsupply : ∀ r ∈ coreWith209027057214463And300475393654783, r < 53936096 →
      r = 5 ∨ r = 1685503 ∨ ∃ s ∈ coreWith209027057214463And300475393654783, r ∣ s + 1 := by decide
  have hOdd (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ t) :
      r = 23 ∨ r = 1685503 := by
    by_cases hr23 : r = 23
    · exact Or.inl hr23
    right
    have hdr : r ∣ p + 1 := ht ▸ hrd.mul_left _
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hdr
    have hrlt := (Nat.le_of_dvd htpos hrd).trans_lt htlt
    have hrC : r ∈ coreWith209027057214463And300475393654783 := by
      by_contra hn
      have hrge := extra_prime_ge_42944070658747_of_150220152141823 hP E hBase hrP
        (fun h => hn ((by decide : coreWith150220152141823 ⊆ coreWith209027057214463And300475393654783) h))
      clear * - hrge hrlt
      omega
    rcases hsupply r hrC hrlt with h5 | h | ⟨s, hs, hsd⟩
    · exact (h5no p hp (h5 ▸ hdr)).elim
    · exact h
    · exact (hpout ((F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s
        (hCore hs) hdr hsd) ▸ hs)).elim
  have hForm : ∃ k l : ℕ, ∃ r : Fin 2, t = 2 ^ k * 23 ^ l * cofactor r := by
    by_cases ht168 : 1685503 ∣ t
    · obtain ⟨u, hu⟩ := ht168
      have huPos : u ≠ 0 := by
        intro hu0
        simp [hu0] at hu
        omega
      have hPure (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ u) : c = 23 := by
        rcases hOdd c hc hc2 (hu ▸ hcd.mul_left _) with h | rfl
        · exact h
        · have hd2 : (1685503 * 1685503 : ℕ) ∣ p + 1 := by
            rw [ht, hu]
            exact (Nat.mul_dvd_mul_left 1685503 hcd).mul_left _
          exact (F6 1685503 hc (by decide) (by decide) p hp hd2).elim
      obtain ⟨k, l, h⟩ := two_pow_mul_pow_of_odd_primes_eq (M := u) (z := 23) huPos hPure
      exact ⟨k, l, 1, by simpa [cofactor, Nat.mul_comm] using hu.trans (congrArg (1685503 * ·) h)⟩
    · obtain ⟨k, l, h⟩ := two_pow_mul_pow_of_odd_primes_eq (M := t) (z := 23)
        (Nat.ne_of_gt htpos) (fun c hc hc2 hcd => (hOdd c hc hc2 hcd).resolve_right
          (fun h => ht168 (h ▸ hcd)))
      exact ⟨k, l, 0, by simpa [cofactor] using h⟩
  obtain ⟨k, l, r, hform⟩ := hForm
  have hkD : (2 ^ k : ℕ) ∣ t := by
    rw [hform]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hlD : (23 ^ l : ℕ) ∣ t := by
    rw [hform]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hk : k < 28 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
    have hle := Nat.le_of_dvd htpos hkD
    clear * - h hle htlt
    omega
  have hl : l < 7 := by
    by_contra! hge
    have h := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hge
    have hle := Nat.le_of_dvd htpos hlD
    clear * - h hle htlt
    omega
  let i : Fin 28 := ⟨k, hk⟩
  let j : Fin 7 := ⟨l, hl⟩
  have hrow := checked_rows i
  simp only [checkedRow, List.all_eq_true] at hrow
  have hcell := hrow j (by simp) r (by simp)
  have heq := ht.trans (congrArg (300475393654783 * ·) hform)
  have hbd : 300475393654782 ≤ p ∧ p < 16206469677802166747167 := ⟨hlo, hhi⟩
  let d := (divisors i).getD ((j : ℕ) * 2 + (r : ℕ)) 0
  have hdvd : 1 < d ∧ d < p ∧ d ∣ p := by
    apply of_decide_eq_true
    simpa only [checkedCell, i, j, ← heq, Nat.add_sub_cancel, if_pos hbd] using hcell
  exact Nat.not_prime_of_dvd_of_lt hdvd.2.2 hdvd.1 hdvd.2.1 (hP p hp).1

/-- When e is even, 300475393654783 has one simple supplier, with the strengthened cutoff. -/
theorem unique_supplier_of_300475393654783_with_209 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hCore : coreWith209027057214463And300475393654783 ⊆ P) :
    ∃! p, p ∈ P ∧ 300475393654783 ∣ p + 1 ∧ 16206469677802166747167 ≤ p := by
  have hBase : insert 300475393654783 coreWith150220152141823 ⊆ P :=
    (by decide : insert 300475393654783 coreWith150220152141823 ⊆
      coreWith209027057214463And300475393654783).trans hCore
  obtain ⟨p, hp, hs⟩ := unique_supplier_of_300475393654783_with_150220152141823 hP E hm he hBase
  exact ⟨p, ⟨hp.1, hp.2.1,
    supplier_300475393654783_ge_16206469677802166747167_with_209_and_300 hP E hm hCore hp.1 hp.2.1⟩,
    fun q hq => hs q ⟨hq.1, hq.2.1, (by decide : 315071286376957739007 ≤ 16206469677802166747167).trans hq.2.2⟩⟩

end OMA.Erdos1052Z23With16927And524287
