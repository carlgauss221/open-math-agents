import Erdos1052Z11After493567Third
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11RefinedSourcesAt493567Third

open scoped BigOperators
open OMA.Erdos1052Z11After493567Third (core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private factorization_le_of_lt_power from Erdos1052Z11Branch223Support
open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private abbrev previousCore := OMA.Erdos1052Z11Without240283.core
private abbrev firstCore := OMA.Erdos1052Z11SourceCutsAt30271Minimum.core

private theorem small_mem_previous_core {P : Finset ℕ} {q : ℕ}
    (hThird : ∀ p ∈ P, p ∉ firstCore → p ≠ 228223 → 493567 ≤ p)
    (hq : q ∈ P) (hlt : q < 30271) : q ∈ previousCore := by
  by_contra hOut
  have hOut' : q ∉ firstCore := by
    simp only [OMA.Erdos1052Z11SourceCutsAt30271Minimum.core, Finset.mem_insert, not_or]
    exact ⟨by omega, hOut⟩
  have := hThird q hq hOut' (by omega)
  omega

private theorem outside_lower_bound {P : Finset ℕ} {q : ℕ}
    (hThird : ∀ p ∈ P, p ∉ firstCore → p ≠ 228223 → 493567 ≤ p)
    (hq : q ∈ P) (hOut : q ∉ core) : 493567 ≤ q := by
  apply hThird q hq
  · intro hc
    exact hOut (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)))
  · intro heq
    exact hOut (heq ▸ (by decide : 228223 ∈ core))

private theorem supported_dvd_below_12000 {x D : ℕ} (hpos : 0 < x) (hlt : x < 12000) (hD : D ≠ 0)
    (hTwo : 2 ^ 13 ∣ D) (hEleven : 11 ^ 3 ∣ D)
    (hSupport : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ x →
      q ∣ D ∧ ¬ q * q ∣ x) : x ∣ D := by
  apply (Nat.factorization_le_iff_dvd hpos.ne' hD).mp
  intro q
  by_cases hz : x.factorization q = 0
  · simp [hz]
  have hq : q.Prime := by
    by_contra hn
    exact hz (Nat.factorization_eq_zero_of_not_prime x hn)
  have hd : q ∣ x := by
    by_contra hn
    exact hz (Nat.factorization_eq_zero_of_not_dvd hn)
  by_cases hq2 : q = 2
  · subst q
    exact (factorization_le_of_lt_power hpos Nat.prime_two (by omega)).trans
      ((Nat.prime_two.pow_dvd_iff_le_factorization hD).mp hTwo)
  by_cases hq11 : q = 11
  · subst q
    have hPrime11 : Nat.Prime 11 := by decide
    exact (factorization_le_of_lt_power hpos hPrime11 (by omega)).trans
      ((hPrime11.pow_dvd_iff_le_factorization hD).mp hEleven)
  obtain ⟨hDq, hSq⟩ := hSupport q hq hq2 hq11 hd
  have hOne : x.factorization q ≤ 1 := by
    by_contra! hBad
    exact hSq (by simpa only [pow_two] using
      ((hq.pow_dvd_iff_le_factorization hpos.ne').mpr (show 2 ≤ x.factorization q by omega)))
  exact hOne.trans ((hq.dvd_iff_one_le_factorization hD).mp hDq)

private def envelope127 : ℕ := 2 ^ 13 * 11 ^ 3 * 1933

private def witness127 : ℕ → ℕ
  | 2048 => 3
  | 2816 => 3
  | 3866 => 3
  | 3872 => 3
  | 4096 => 17
  | 5324 => 3
  | 5632 => 7
  | 7732 => 7
  | 7744 => 5
  | 8192 => 3
  | _ => 0

private def cell127 (k : ℕ) : Bool :=
  if 1944 ≤ k ∧ k ∣ envelope127 ∧ k ≠ 2662 then
    let p := 254 * k - 1
    let d := witness127 k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checked127 : (List.range 10648).all cell127 = true := by decide +kernel

private def envelope1933 : ℕ := 2 ^ 13 * 11 ^ 3

private def witness1933 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 7
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 17
  | 32 => 3
  | 44 => 3
  | 64 => 11
  | 88 => 7
  | 121 => 5
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 256 => 5
  | 352 => 41
  | 484 => 331
  | 512 => 3
  | 704 => 3
  | 968 => 3
  | 1024 => 19
  | 1331 => 3
  | 1408 => 43
  | 1936 => 5
  | 2048 => 3
  | 2662 => 37
  | 2816 => 3
  | 3872 => 3
  | 4096 => 5
  | 5324 => 3
  | 5632 => 7
  | _ => 0

private def cell1933 (k : ℕ) : Bool :=
  if 0 < k ∧ k ∣ envelope1933 then
    let p := 3866 * k - 1
    let d := witness1933 k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checked1933 : (List.range 7744).all cell1933 = true := by decide +kernel

/-- In the 493567-third subcase, an assigned source of 127 is 676147 or at least 2704591. -/
theorem assigned_source127_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : core ⊆ P) (hThird : ∀ p ∈ P, p ∉ firstCore → p ≠ 228223 → 493567 ≤ p)
    {p : ℕ} (hp : p ∈ P) (hd : 127 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 127 ≤ q) :
    p = 676147 ∨ 2704591 ≤ p := by
  by_cases hn : p = 676147
  · exact Or.inl hn
  right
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
  have hkLt : k < 10648 := by omega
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
  have hcond : 1944 ≤ k ∧ k ∣ envelope127 ∧ k ≠ 2662 := ⟨hkLo, hD, hkNe⟩
  have hEq : 254 * k - 1 = p := by omega
  have hrow := List.all_eq_true.mp checked127 k (List.mem_range.mpr hkLt)
  have hfactor : 1 < witness127 k ∧ witness127 k < p ∧ witness127 k ∣ p :=
    of_decide_eq_true (by simpa only [cell127, if_pos hcond, hEq] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 (hP p hp).1

/-- In the same subcase, an assigned source of 1933 is at least 29938303. -/
theorem assigned_source1933_ge {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hThird : ∀ p ∈ P, p ∉ firstCore → p ≠ 228223 → 493567 ≤ p)
    {p : ℕ} (hp : p ∈ P) (hd : 1933 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1933 ≤ q) :
    29938303 ≤ p := by
  by_contra! hlt
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, _, _, _, F6, _, _⟩ := facts hP hK E
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 1933) hd2 hd
  change p + 1 = 3866 * k at hk
  have hkPos : 0 < k := by omega
  have hkLt : k < 7744 := by omega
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
  have hcond : 0 < k ∧ k ∣ envelope1933 := ⟨hkPos, hD⟩
  have hEq : 3866 * k - 1 = p := by omega
  have hrow := List.all_eq_true.mp checked1933 k (List.mem_range.mpr hkLt)
  have hfactor : 1 < witness1933 k ∧ witness1933 k < p ∧ witness1933 k ∣ p :=
    of_decide_eq_true (by simpa only [cell1933, if_pos hcond, hEq] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 (hP p hp).1

private def witness493567 : ℕ → ℕ
  | 1 => 7
  | 2 => 3
  | 4 => 5
  | 8 => 3
  | 11 => 3
  | 16 => 41
  | 22 => 7
  | 32 => 3
  | 44 => 3
  | 64 => 5
  | 88 => 19
  | 121 => 5501
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | _ => 0

/-- An assigned source of 493567 is at least 252706303. -/
theorem assigned_source493567_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 493567 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 493567 ≤ q) :
    252706303 ≤ p := by
  have h := smooth_source_cases (N := 256) (witness := witness493567) (exceptions := ∅)
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

end OMA.Erdos1052Z11RefinedSourcesAt493567Third
