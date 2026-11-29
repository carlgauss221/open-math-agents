import Erdos1052Z11RefinedSourcesAt493567Third
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SourcesAt5722111Minimum

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.Erdos1052Z11RefinedSourcesAt493567Third (assigned_source1933_ge)
open private small_mem_previous_core supported_dvd_below_12000 envelope1933
  from Erdos1052Z11RefinedSourcesAt493567Third
open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private abbrev firstCore := OMA.Erdos1052Z11SourceCutsAt30271Minimum.core

private def witness1933 (k : ℕ) : ℕ := if k = 10648 then 151 else 3

private def cell1933 (k : ℕ) : Bool :=
  if 7744 ≤ k ∧ k ∣ envelope1933 ∧ k ≠ 7744 then
    let p := 3866 * k - 1
    let d := witness1933 k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checked1933 :
    (List.range 4256).all (fun k => cell1933 (k + 7744)) = true := by
  decide +kernel

/-- The nearest assigned source of 1933 is 29938303, with a gap to the others. -/
theorem assigned_source1933_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hThird : ∀ p ∈ P, p ∉ firstCore → p ≠ 228223 → 493567 ≤ p)
    {p : ℕ} (hp : p ∈ P) (hd : 1933 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1933 ≤ q) :
    p = 29938303 ∨ 46391999 ≤ p := by
  by_cases hpEq : p = 29938303
  · exact Or.inl hpEq
  refine Or.inr ?_
  by_contra! hlt
  have hlo := assigned_source1933_ge hP E hThird hp hd hmin
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, _, _, _, F6, _, _⟩ := facts hP hK E
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 1933) hd2 hd
  change p + 1 = 3866 * k at hk
  have hkPos : 0 < k := by omega
  have hkLt : k < 12000 := by omega
  have hkD : k ∣ p + 1 := ⟨3866, by omega⟩
  have hD : k ∣ envelope1933 := by
    refine supported_dvd_below_12000 hkPos (by omega) (by decide) (by decide) (by decide) ?_
    intro q hq hq2 hq11 hqk
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqLo := hmin q hq hq2 (by simpa using hq11) hqd
    have hqSize := Nat.le_of_dvd hkPos hqk
    have hqC := small_mem_previous_core hThird hqP (by omega)
    simp only [OMA.Erdos1052Z11Without240283.core, Finset.mem_insert, Finset.mem_singleton] at hqC
    have hqEq : q = 1933 := by omega
    subst q
    obtain ⟨j, hj⟩ := hqk
    exact (F6 1933 (by decide) (by decide) (by decide) p hp ⟨2 * j, by omega⟩).elim
  have hLow : 7744 ≤ k := by omega
  have hne : k ≠ 7744 := by omega
  have hSub : k - 7744 < 4256 := by omega
  have hcond : 7744 ≤ k ∧ k ∣ envelope1933 ∧ k ≠ 7744 := ⟨hLow, hD, hne⟩
  have hEq : 3866 * k - 1 = p := by omega
  have hrow := List.all_eq_true.mp checked1933 (k - 7744) (List.mem_range.mpr hSub)
  rw [Nat.sub_add_cancel hLow] at hrow
  have hfactor : 1 < witness1933 k ∧ witness1933 k < p ∧ witness1933 k ∣ p :=
    of_decide_eq_true (by simpa only [cell1933, if_pos hcond, hEq] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 (hP p hp).1


/-- An assigned source of 5722111 is at least 366215103. -/
theorem assigned_source5722111_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 5722111 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 5722111 ≤ q) :
    366215103 ≤ p := by
  have h := smooth_source_cases (N := 32)
    (witness := fun k =>
      if k = 1 then 2753 else if k = 4 then 13 else if k = 16 then 11 else if k = 22 then 59 else 3)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

/-- An assigned source of 29938303 is at least 479012847. -/
theorem assigned_source29938303_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 29938303 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 29938303 ≤ q) :
    479012847 ≤ p := by
  have h := smooth_source_cases (N := 8)
    (witness := fun k => if k = 1 then 5 else if k = 4 then 13 else 3)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

/-- An assigned source of 77948683 is at least 1247178927. -/
theorem assigned_source77948683_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 77948683 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 77948683 ≤ q) :
    1247178927 ≤ p := by
  have h := smooth_source_cases (N := 8)
    (witness := fun k => if k = 1 then 5 else if k = 4 then 7 else 3)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

end OMA.Erdos1052Z11SourcesAt5722111Minimum
