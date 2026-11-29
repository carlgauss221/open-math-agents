import Erdos1052Z11SourceCutsAt82903
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SourceCutsAt117127Minimum

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_dvd from Erdos1052Z11Source127Without1783
open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def envelope : ℕ := 2 ^ 11 * 11 ^ 3 * 127 * 241 * 1783 * 1933

private def witness : ℕ → ℕ
  | 1397 => 3
  | 1408 => 19
  | 1928 => 3
  | 1936 => 5
  | 2032 => 37
  | 2048 => 3
  | 2651 => 3
  | _ => 0

private def cell (k : ℕ) : Bool :=
  if 1362 ≤ k ∧ k ∣ envelope ∧ k ≠ 1783 ∧ k ≠ 1933 then
    let p := 86 * k - 1
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem verified : (List.range 2654).all cell = true := by decide +kernel

/-- With all additional simple primes at least 117127, an assigned source
of 43 is 153337, 166237, or at least 228243. -/
theorem assigned_source43_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (he4 : e % 4 = 2) (hC : core ⊆ P)
    (hMin : ∀ q ∈ P, q ∉ core → 117127 ≤ q)
    {p : ℕ} (hp : p ∈ P) (hd : 43 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 43 ≤ q) :
    p = 153337 ∨ p = 166237 ∨ 228243 ≤ p := by
  by_cases h1 : p = 153337
  · exact Or.inl h1
  by_cases h2 : p = 166237
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  by_contra! hlt
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  have hNoCore : ∀ q ∈ core, ¬ 43 ∣ q + 1 := by decide
  have hpOut : p ∉ core := fun hOn => hNoCore p hOn hd
  have hpLo := hMin p hp hpOut
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 43) hd2 hd
  change p + 1 = 86 * k at hk
  have hkPos : 0 < k := by omega
  have hkLo : 1362 ≤ k := by omega
  have hkLt : k < 2654 := by omega
  have hkD : k ∣ p + 1 := ⟨86, by omega⟩
  have hD : k ∣ envelope := by
    refine supported_dvd hkPos (by omega) (by decide) (by decide) (by decide) ?_
    intro q hq hq2 hq11 hqk
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqLeast := hmin q hq hq2 (by simpa using hq11) hqd
    have hqSize := Nat.le_of_dvd hkPos hqk
    have hqC : q ∈ core := by
      by_contra hOut
      have := hMin q hqP hOut
      omega
    refine ⟨?_, fun hs => F6 q hq hq2 (by simpa using hq11) p hp (hs.trans hkD)⟩
    have hCases : q = 43 ∨ q = 61 ∨ q = 127 ∨ q = 223 ∨ q = 241 ∨
        q = 967 ∨ q = 1783 ∨ q = 1933 := by
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at hqC
      omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨j, hj⟩ := hqk
      exact (F6 43 (by decide) (by decide) (by decide) p hp ⟨2 * j, by omega⟩).elim
    · exact (F8 61 (by decide) (by decide) (by decide)
        (sixty_one_dvd_eleven_pow_add_one he4) p hp hqd).elim
    · decide
    · exact (hpOut (F3 223 (by decide) (by decide) (by decide) p hp 1783
        (hC (by decide)) hqd (by decide) ▸ (by decide : 1783 ∈ core))).elim
    · decide
    · exact (hpOut (F3 967 (by decide) (by decide) (by decide) p hp 1933
        (hC (by decide)) hqd (by decide) ▸ (by decide : 1933 ∈ core))).elim
    · decide
    · decide
  have hrow := List.all_eq_true.mp verified k (List.mem_range.mpr hkLt)
  have hEq : 86 * k - 1 = p := by omega
  have hn1 : k ≠ 1783 := by omega
  have hn2 : k ≠ 1933 := by omega
  have hcond : 1362 ≤ k ∧ k ∣ envelope ∧ k ≠ 1783 ∧ k ≠ 1933 := ⟨hkLo, hD, hn1, hn2⟩
  have hfactor : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond, hEq] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 (hP p hp).1

/-- A source assigned to 166237 is 332473 or at least 2659791. -/
theorem assigned_source166237_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 166237 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 166237 ≤ q) :
    p = 332473 ∨ 2659791 ≤ p := by
  have h := smooth_source_cases (N := 8) (witness := fun k => if k = 2 then 3 else 5)
    (exceptions := {332473}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

/-- A source assigned to 332473 is at least 2659783. -/
theorem assigned_source332473_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 332473 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 332473 ≤ q) :
    2659783 ≤ p := by
  have h := smooth_source_cases (N := 4) (witness := fun k => if k = 2 then 3 else 5)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

end OMA.Erdos1052Z11SourceCutsAt117127Minimum
