import Erdos1052Z11RefinedSourcesAt493567Third
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source2704591At493567Third

open scoped BigOperators
open OMA.Erdos1052Z11After493567Third (core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private small_mem_previous_core outside_lower_bound supported_dvd_below_12000
  envelope127 witness127 cell127 checked127 from Erdos1052Z11RefinedSourcesAt493567Third
open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903

set_option maxRecDepth 25000
set_option maxHeartbeats 4500000

private abbrev firstCore := OMA.Erdos1052Z11SourceCutsAt30271Minimum.core

private def extendedCell127 (k : ℕ) : Bool :=
  if 10648 ≤ k ∧ k ∣ envelope127 ∧ k ≠ 10648 then
    let p := 254 * k - 1
    decide (1 < 3 ∧ 3 < p ∧ 3 ∣ p)
  else true

private theorem checked_extension :
    (List.range 1352).all (fun k => extendedCell127 (k + 10648)) = true := by decide +kernel

/-- In the 493567-third subcase, an assigned source of 127 is 676147, 2704591, or at least 3047999. -/
theorem assigned_source127_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : core ⊆ P) (hThird : ∀ p ∈ P, p ∉ firstCore → p ≠ 228223 → 493567 ≤ p)
    {p : ℕ} (hp : p ∈ P) (hd : 127 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 127 ≤ q) :
    p = 676147 ∨ p = 2704591 ∨ 3047999 ≤ p := by
  by_cases hn : p = 676147
  · exact Or.inl hn
  by_cases hn2704591 : p = 2704591
  · exact Or.inr (Or.inl hn2704591)
  refine Or.inr (Or.inr ?_)
  by_contra! hlt
  have hNoCore : ∀ q ∈ core, ¬ 127 ∣ q + 1 := by decide
  have hpLo := outside_lower_bound hThird hp (fun hpC => hNoCore p hpC hd)
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 127) hd2 hd
  change p + 1 = 254 * k at hk
  have hkPos : 0 < k := by omega
  have hkLt : k < 12000 := by omega
  have hkD : k ∣ p + 1 := ⟨254, by omega⟩
  have hD : k ∣ envelope127 := by
    refine supported_dvd_below_12000 hkPos (by omega) (by decide) (by decide) (by decide) ?_
    intro q hq hq2 hq11 hqk
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqLo := hmin q hq hq2 (by simpa using hq11) hqd
    have hqSize := Nat.le_of_dvd hkPos hqk
    have hqC := small_mem_previous_core hThird hqP (by omega)
    simp only [OMA.Erdos1052Z11Without240283.core, Finset.mem_insert, Finset.mem_singleton] at hqC
    have hCases : q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 ∨ q = 1783 ∨ q = 1933 := by omega
    refine ⟨?_, fun hs => F6 q hq hq2 (by simpa using hq11) p hp (hs.trans hkD)⟩
    have used (r : ℕ) (hr : r ∈ core) (hrd : q ∣ r + 1) (hNo : ¬ 127 ∣ r + 1) : False :=
      hNo (F3 q hq hq2 (by simpa using hq11) p hp r (hC hr) hqd hrd ▸ hd)
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨j, hj⟩ := hqk
      exact (F6 127 (by decide) (by decide) (by decide) p hp ⟨2 * j, by omega⟩).elim
    · exact (used 1783 (by decide) (by decide) (by decide)).elim
    · exact (used 493567 (by decide) (by decide) (by decide)).elim
    · exact (used 1933 (by decide) (by decide) (by decide)).elim
    · exact (used 228223 (by decide) (by decide) (by decide)).elim
    · decide
  have hkLo : 1944 ≤ k := by omega
  have hkNe : k ≠ 2662 := by omega
  have hEq : 254 * k - 1 = p := by omega
  by_cases hOld : k < 10648
  · have hcond : 1944 ≤ k ∧ k ∣ envelope127 ∧ k ≠ 2662 := ⟨hkLo, hD, hkNe⟩
    have hrow := List.all_eq_true.mp checked127 k (List.mem_range.mpr hOld)
    have hfactor : 1 < witness127 k ∧ witness127 k < p ∧ witness127 k ∣ p :=
      of_decide_eq_true (by simpa only [cell127, if_pos hcond, hEq] using hrow)
    exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 (hP p hp).1
  · have hkMin : 10648 ≤ k := by omega
    have hkSub : k - 10648 < 1352 := by omega
    have hkNe' : k ≠ 10648 := by omega
    have hrow := List.all_eq_true.mp checked_extension (k - 10648) (List.mem_range.mpr hkSub)
    rw [Nat.sub_add_cancel hkMin] at hrow
    have hcond : 10648 ≤ k ∧ k ∣ envelope127 ∧ k ≠ 10648 := ⟨hkMin,hD,hkNe'⟩
    have hfactor : 1 < 3 ∧ 3 < p ∧ 3 ∣ p :=
      of_decide_eq_true (by simpa only [extendedCell127, if_pos hcond, hEq] using hrow)
    exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 (hP p hp).1

/-- A source assigned to 2704591 is 5409181 or at least 21636727. -/
theorem assigned_source2704591_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 2704591 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 2704591 ≤ q) :
    p = 5409181 ∨ 21636727 ≤ p := by
  have h := smooth_source_cases (N := 4) (witness := fun _ => 3) (exceptions := {5409181})
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

/-- A source assigned to 5409181 is 10818361 or at least 43273447. -/
theorem assigned_source5409181_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 5409181 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 5409181 ≤ q) :
    p = 10818361 ∨ 43273447 ≤ p := by
  have h := smooth_source_cases (N := 4) (witness := fun _ => 3) (exceptions := {10818361})
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

/-- An assigned source of 10818361 is at least 346187551. -/
theorem assigned_source10818361_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 10818361 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 10818361 ≤ q) :
    346187551 ≤ p := by
  have h := smooth_source_cases (N := 16)
    (witness := fun k => if k = 1 then 23 else if k = 4 then 7 else 3)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

end OMA.Erdos1052Z11Source2704591At493567Third
