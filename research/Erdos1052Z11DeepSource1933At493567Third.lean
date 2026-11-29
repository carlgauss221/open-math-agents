import Erdos1052Z11SourcesAt5722111Minimum
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DeepSource1933At493567Third

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.Erdos1052Z11SourcesAt5722111Minimum (assigned_source1933_cases)
open private two_dvd_succ from Erdos1052Z11UniqueSource862117
open private small_mem_previous_core from Erdos1052Z11RefinedSourcesAt493567Third

set_option maxRecDepth 16384
set_option maxHeartbeats 500000

private abbrev firstCore := OMA.Erdos1052Z11SourceCutsAt30271Minimum.core

private def witness (k : ℕ) : ℕ :=
  if k = 14641 then 5 else if k = 16384 then 7 else 3

private def cell (k : ℕ) : Bool :=
  if 12000 ≤ k ∧ k < 22528 then
    let p := 3866 * k - 1
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def row (a : ℕ) : Bool := (List.range 5).all fun b => cell (2 ^ a * 11 ^ b)

private theorem checked (a : Fin 15) : row a = true := by
  fin_cases a <;> decide +kernel

/-- For the third-minimum branch, the source of 1933 assigned to it is 29938303 or at least 87093247. -/
theorem assigned_source1933_cases_deep {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hThird : ∀ p ∈ P, p ∉ firstCore → p ≠ 228223 → 493567 ≤ p)
    {p : ℕ} (hp : p ∈ P) (hd : 1933 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1933 ≤ q) :
    p = 29938303 ∨ 87093247 ≤ p := by
  rcases assigned_source1933_cases hP E hThird hp hd hmin with hnear | hLo
  · exact Or.inl hnear
  refine Or.inr ?_
  by_contra! hHi
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, _, _, _, F6, _, _⟩ := facts hP hK E
  have hd2 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 1933) hd2 hd
  change p + 1 = 3866 * k at hk
  have hkPos : 0 < k := Nat.pos_of_ne_zero (fun hk0 =>
    Nat.succ_ne_zero p (hk.trans (by simp [hk0])))
  have hkLo : 12000 ≤ k := by
    by_contra! hkLt
    have hprod : 3866 * k < 46392000 := Nat.mul_lt_mul_of_pos_left hkLt (by decide)
    rw [← hk] at hprod
    exact (not_lt_of_ge (Nat.succ_le_succ hLo)) hprod
  have hkHi : k < 22528 := by
    by_contra! hkGe
    have hprod : 87093248 ≤ 3866 * k := Nat.mul_le_mul_left 3866 hkGe
    rw [← hk] at hprod
    exact (not_le_of_gt hHi) (Nat.le_of_succ_le_succ hprod)
  have hkD : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
  have hSupport (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqk : q ∣ k) : q = 11 := by
    by_contra hq11
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqLo := hmin q hq hq2 (by simpa using hq11) hqd
    have hqHi := (Nat.le_of_dvd hkPos hqk).trans_lt hkHi
    have hqC := small_mem_previous_core hThird hqP (hqHi.trans (by decide))
    have hSingle : ∀ r ∈ OMA.Erdos1052Z11Without240283.core, 1933 ≤ r → r = 1933 := by decide
    have hqEq := hSingle q hqC hqLo
    subst q
    obtain ⟨t, ht⟩ := hqk
    exact F6 1933 (by decide) (by decide) (by decide) p hp
      ⟨2 * t, by rw [hk, ht]; ring⟩
  obtain ⟨a, b, hform⟩ := two_pow_mul_pow_of_odd_primes_eq hkPos.ne' hSupport
  have ha : a < 15 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hle : 2 ^ a ≤ k := hform.symm ▸ Nat.le_mul_of_pos_right _ (by positivity)
    exact (not_le_of_gt hkHi) ((by decide : 22528 ≤ 2 ^ 15).trans (hpow.trans hle))
  have hb : b < 5 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    have hle : 11 ^ b ≤ k := hform.symm ▸ Nat.le_mul_of_pos_left _ (by positivity)
    exact (not_le_of_gt hkHi) ((by decide : 22528 ≤ 11 ^ 5).trans (hpow.trans hle))
  have hr := checked ⟨a, ha⟩
  unfold row at hr
  have hcell := List.all_eq_true.mp hr b (List.mem_range.mpr hb)
  change cell (2 ^ a * 11 ^ b) = true at hcell
  rw [← hform] at hcell
  have heq : 3866 * k - 1 = p := by rw [← hk, Nat.add_sub_cancel]
  have hfac : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos (And.intro hkLo hkHi), heq] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hfac.2.2 hfac.1 hfac.2.1 (hP p hp).1

end OMA.Erdos1052Z11DeepSource1933At493567Third
