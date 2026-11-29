import Erdos1052Z11SourceCutsAt30271Minimum
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SourceCutsAt228223Second

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum (core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private factorization_le_of_lt_power from Erdos1052Z11Branch223Support
open private supported_dvd from Erdos1052Z11Source127Without1783
open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903
open private envelope241 witness241 cell241 verified241
  from Erdos1052Z11SourceCutsAt30271Minimum

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

private abbrev previousCore := OMA.Erdos1052Z11Without240283.core

private theorem small_mem_previous_core {P : Finset ℕ} {q : ℕ}
    (hMin : ∀ p ∈ P, p ∉ core → 228223 ≤ p) (hq : q ∈ P) (hlt : q < 30271) :
    q ∈ previousCore := by
  by_contra hOut
  have hOut' : q ∉ core := by
    simp only [core, Finset.mem_insert, not_or]
    exact ⟨by omega, hOut⟩
  have := hMin q hq hOut'
  omega

/-- With the second additional prime at least 228223, any assigned source
of 241 is 493567 or at least 933151. -/
theorem assigned_source241_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : core ⊆ P) (hMin : ∀ q ∈ P, q ∉ core → 228223 ≤ q)
    {p : ℕ} (hp : p ∈ P) (hd : 241 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 241 ≤ q) :
    p = 493567 ∨ 933151 ≤ p := by
  by_cases h493567 : p = 493567
  · exact Or.inl h493567
  right
  by_contra! hlt
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have hNoCore : ∀ q ∈ core, ¬ 241 ∣ q + 1 := by decide
  have hpOut : p ∉ core := fun hpC => hNoCore p hpC hd
  have hpLo := hMin p hp hpOut
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 241) hd2 hd
  change p + 1 = 482 * k at hk
  have hkPos : 0 < k := by omega
  have hkLo : 474 ≤ k := by omega
  have hkLt : k < 1936 := by omega
  have hkD : k ∣ p + 1 := ⟨482, by omega⟩
  have hD : k ∣ envelope241 := by
    refine supported_dvd hkPos (by omega) (by decide) (by decide) (by decide) ?_
    intro q hq hq2 hq11 hqk
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqLo := hmin q hq hq2 (by simpa using hq11) hqd
    have hqSize := Nat.le_of_dvd hkPos hqk
    have hqC := small_mem_previous_core hMin hqP (by omega)
    have hCases : q = 241 ∨ q = 967 ∨ q = 1783 ∨ q = 1933 := by
      simp only [OMA.Erdos1052Z11Without240283.core, Finset.mem_insert, Finset.mem_singleton] at hqC
      omega
    refine ⟨?_, fun hs => F6 q hq hq2 (by simpa using hq11) p hp (hs.trans hkD)⟩
    rcases hCases with rfl | rfl | rfl | rfl
    · obtain ⟨j, hj⟩ := hqk
      exact (F6 241 (by decide) (by decide) (by decide) p hp ⟨2 * j, by omega⟩).elim
    · exact (hpOut (F3 967 (by decide) (by decide) (by decide) p hp 1933
        (hC (by decide)) hqd (by decide) ▸ (by decide : 1933 ∈ core))).elim
    · decide
    · decide
  have hrow := List.all_eq_true.mp verified241 k (List.mem_range.mpr hkLt)
  have hEq : 482 * k - 1 = p := by omega
  have hn : k ≠ 1024 := by omega
  have hcond : 474 ≤ k ∧ k ∣ envelope241 ∧ k ≠ 1024 := ⟨hkLo, hD, hn⟩
  have hfactor : 1 < witness241 k ∧ witness241 k < p ∧ witness241 k ∣ p :=
    of_decide_eq_true (by simpa only [cell241, if_pos hcond, hEq] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 (hP p hp).1

private theorem supported_dvd_below_4096 {x D : ℕ} (hpos : 0 < x) (hlt : x < 4096) (hD : D ≠ 0)
    (hTwo : 2 ^ 11 ∣ D) (hEleven : 11 ^ 3 ∣ D)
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

private def envelope127 : ℕ := 2 ^ 11 * 11 ^ 3 * 241

private def witness127 : ℕ → ℕ
  | 964 => 5
  | 968 => 3
  | 1024 => 5
  | 1331 => 3
  | 1408 => 43
  | 1928 => 3
  | 1936 => 7
  | 2048 => 3
  | 2651 => 3
  | 2816 => 3
  | _ => 0

private def cell127 (k : ℕ) : Bool :=
  if 899 ≤ k ∧ k ∣ envelope127 ∧ k ≠ 2662 then
    let p := 254 * k - 1
    let d := witness127 k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checked127 : (List.range 3308).all cell127 = true := by decide +kernel

/-- When 228223 is the second additional simple prime, a source assigned
to 127 is 676147 or at least 840231. -/
theorem assigned_source127_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : core ⊆ P) (h228223 : 228223 ∈ P)
    (hMin : ∀ q ∈ P, q ∉ core → 228223 ≤ q)
    {p : ℕ} (hp : p ∈ P) (hd : 127 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 127 ≤ q) :
    p = 676147 ∨ 840231 ≤ p := by
  by_cases h676147 : p = 676147
  · exact Or.inl h676147
  right
  by_contra! hlt
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have hNoCore : ∀ q ∈ core, ¬ 127 ∣ q + 1 := by decide
  have hpLo := hMin p hp (fun hpC => hNoCore p hpC hd)
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 127) hd2 hd
  change p + 1 = 254 * k at hk
  have hkPos : 0 < k := by omega
  have hkLo : 899 ≤ k := by omega
  have hkLt : k < 3308 := by omega
  have hkD : k ∣ p + 1 := ⟨254, by omega⟩
  have hn1933 : ¬ 1933 ∣ k := by
    rintro ⟨j, hj⟩
    have hEq : p = 490981 := by omega
    have hPrime := (hP p hp).1
    rw [hEq] at hPrime
    exact Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 490981) (by decide) (by decide) hPrime
  have hD : k ∣ envelope127 := by
    refine supported_dvd_below_4096 hkPos (by omega) (by decide) (by decide) (by decide) ?_
    intro q hq hq2 hq11 hqk
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqLo := hmin q hq hq2 (by simpa using hq11) hqd
    have hqSize := Nat.le_of_dvd hkPos hqk
    have hqC := small_mem_previous_core hMin hqP (by omega)
    have hCases : q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 ∨ q = 1783 ∨ q = 1933 := by
      simp only [OMA.Erdos1052Z11Without240283.core, Finset.mem_insert, Finset.mem_singleton] at hqC
      omega
    refine ⟨?_, fun hs => F6 q hq hq2 (by simpa using hq11) p hp (hs.trans hkD)⟩
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨j, hj⟩ := hqk
      exact (F6 127 (by decide) (by decide) (by decide) p hp ⟨2 * j, by omega⟩).elim
    · have eq := F3 223 (by decide) (by decide) (by decide) p hp 1783 (hC (by decide)) hqd (by decide)
      exact ((by decide : ¬ 127 ∣ 1783 + 1) (eq ▸ hd)).elim
    · decide
    · have eq := F3 967 (by decide) (by decide) (by decide) p hp 1933 (hC (by decide)) hqd (by decide)
      exact ((by decide : ¬ 127 ∣ 1933 + 1) (eq ▸ hd)).elim
    · have eq := F3 1783 (by decide) (by decide) (by decide) p hp 228223 h228223 hqd (by decide)
      exact ((by decide : ¬ 127 ∣ 228223 + 1) (eq ▸ hd)).elim
    · exact (hn1933 hqk).elim
  have hrow := List.all_eq_true.mp checked127 k (List.mem_range.mpr hkLt)
  have hEq : 254 * k - 1 = p := by omega
  have hn : k ≠ 2662 := by omega
  have hcond : 899 ≤ k ∧ k ∣ envelope127 ∧ k ≠ 2662 := ⟨hkLo, hD, hn⟩
  have hfactor : 1 < witness127 k ∧ witness127 k < p ∧ witness127 k ∣ p :=
    of_decide_eq_true (by simpa only [cell127, if_pos hcond, hEq] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 (hP p hp).1

/-- An assigned source of 676147 is 1352293 or at least 29750467. -/
theorem assigned_source676147_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 676147 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 676147 ≤ q) :
    p = 1352293 ∨ 29750467 ≤ p := by
  have h := smooth_source_cases (N := 22)
    (witness := fun k => if k = 4 then 5 else if k = 16 then 11 else 3)
    (exceptions := {1352293}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

/-- An assigned source of 1352293 is at least 10818343. -/
theorem assigned_source1352293_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1352293 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1352293 ≤ q) :
    10818343 ≤ p := by
  have h := smooth_source_cases (N := 4) (witness := fun k => if k = 1 then 5 else 3)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

end OMA.Erdos1052Z11SourceCutsAt228223Second
