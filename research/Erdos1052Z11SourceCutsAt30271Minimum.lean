import Erdos1052Z11Source30271
import Erdos1052Z11CutoffsAfter30271
import Erdos1052Z11SourceCutsAt82903
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SourceCutsAt30271Minimum

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_dvd prime_in_exceptions verified_cofactors cofactorEnvelope
  from Erdos1052Z11Source127Without1783
open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private abbrev previousCore := OMA.Erdos1052Z11Without240283.core

def core : Finset ℕ := insert 30271 previousCore

private theorem small_mem_previous_core {P : Finset ℕ} {q : ℕ}
    (hMin : ∀ p ∈ P, p ∉ core → 228224 ≤ p) (hq : q ∈ P) (hlt : q < 30271) :
    q ∈ previousCore := by
  by_contra hOut
  have hOut' : q ∉ core := by
    simp only [core, Finset.mem_insert, not_or]
    exact ⟨by omega, hOut⟩
  have := hMin q hq hOut'
  omega

export OMA.Erdos1052Z11Source30271 (assigned_source30271_cases assigned_source1331923_ge)

private def witness493567 : ℕ → ℕ
  | 1 => 7
  | 2 => 3
  | 4 => 5
  | 8 => 3
  | 11 => 3
  | 16 => 41
  | 22 => 7
  | _ => 0

/-- An assigned source of 493567 satisfies this finite cutoff. -/
theorem assigned_source493567_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 493567 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 493567 ≤ q) :
    31588287 ≤ p := by
  have h := smooth_source_cases (N := 32) (witness := witness493567) (exceptions := ∅)
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness452881 : ℕ → ℕ
  | 2 => 3
  | 4 => 41
  | 8 => 3
  | 11 => 3
  | 16 => 7
  | 22 => 19
  | _ => 0

/-- An assigned source of 452881 satisfies this finite cutoff. -/
theorem assigned_source452881_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 452881 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 452881 ≤ q) :
    p = 905761 ∨ 28984383 ≤ p := by
  have h := smooth_source_cases (N := 32) (witness := witness452881) (exceptions := {905761})
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

private def witness905761 : ℕ → ℕ
  | 1 => 47
  | 2 => 3
  | 4 => 19
  | 8 => 3
  | 11 => 3
  | _ => 0

/-- An assigned source of 905761 satisfies this finite cutoff. -/
theorem assigned_source905761_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 905761 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 905761 ≤ q) :
    28984351 ≤ p := by
  have h := smooth_source_cases (N := 16) (witness := witness905761) (exceptions := ∅)
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def envelope241 : ℕ := 2 ^ 11 * 11 ^ 3 * 1783 * 1933

private def witness241 : ℕ → ℕ
  | 484 => 79
  | 512 => 3
  | 704 => 3
  | 968 => 3
  | 1331 => 3
  | 1408 => 5
  | 1783 => 5
  | 1933 => 5
  | _ => 0

private def cell241 (k : ℕ) : Bool :=
  if 474 ≤ k ∧ k ∣ envelope241 ∧ k ≠ 1024 then
    let p := 482 * k - 1
    let d := witness241 k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem verified241 : (List.range 1936).all cell241 = true := by decide +kernel

/-- With the second additional prime at least 228224, any assigned source
of 241 is 493567 or at least 933151. -/
theorem assigned_source241_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : core ⊆ P) (hMin : ∀ q ∈ P, q ∉ core → 228224 ≤ q)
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

/-- With the second additional simple prime at least 228224 and
452881 is absent, an assigned source of 127 must be at least 676147. -/
theorem assigned_source127_ge {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hMin : ∀ q ∈ P, q ∉ core → 228224 ≤ q) (hno452881 : 452881 ∉ P)
    {p : ℕ} (hp : p ∈ P) (hd : 127 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 127 ≤ q) :
    676147 ≤ p := by
  by_contra! hlt
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, _, _, _, F6, _, _⟩ := facts hP hK E
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 127) hd2 hd
  change p + 1 = 254 * k at hk
  have hkPos : 0 < k := by omega
  have hkLt : k < 2662 := by omega
  have hkD : k ∣ p + 1 := ⟨254, by omega⟩
  have hn1783 : ¬ 1783 ∣ k := by
    rintro ⟨j, hj⟩
    have hEq : p = 452881 := by omega
    exact hno452881 (hEq ▸ hp)
  have hn1933 : ¬ 1933 ∣ k := by
    rintro ⟨j, hj⟩
    have hEq : p = 490981 := by omega
    have hPrime := (hP p hp).1
    rw [hEq] at hPrime
    exact Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 490981) (by decide) (by decide) hPrime
  have hD : k ∣ cofactorEnvelope := by
    refine supported_dvd hkPos (by omega) (by decide) (by decide) (by decide) ?_
    intro q hq hq2 hq11 hqk
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqSize := Nat.le_of_dvd hkPos hqk
    have hqC := small_mem_previous_core hMin hqP (by omega)
    have hqLo := hmin q hq hq2 (by simpa using hq11) hqd
    refine ⟨?_, fun hs => F6 q hq hq2 (by simpa using hq11) p hp (hs.trans hkD)⟩
    have hCases : q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 ∨ q = 1783 ∨ q = 1933 := by
      simp only [OMA.Erdos1052Z11Without240283.core, Finset.mem_insert, Finset.mem_singleton] at hqC
      omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨j, hj⟩ := hqk
      exact (F6 127 (by decide) (by decide) (by decide) p hp ⟨2 * j, by omega⟩).elim
    · decide
    · decide
    · decide
    · exact (hn1783 hqk).elim
    · exact (hn1933 hqk).elim
  let ki : Fin 2662 := ⟨k, hkLt⟩
  have hp' : 254 * (ki : ℕ) - 1 = p := by dsimp [ki]; omega
  have hmem := prime_in_exceptions ki verified_cofactors hD (hp'.symm ▸ (hP p hp).1)
  have hEq : p = 240283 := by simpa only [hp', Finset.mem_singleton] using hmem
  rw [hEq] at hmin
  exact (by decide : ¬ 127 ≤ 43).elim (hmin 43 (by decide) (by decide) (by decide) (by decide))

end OMA.Erdos1052Z11SourceCutsAt30271Minimum
