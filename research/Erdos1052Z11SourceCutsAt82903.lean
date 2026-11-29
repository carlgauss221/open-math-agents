import Erdos1052Z11Without240283
import Erdos1052Z11Source127Without1783
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SourceCutsAt82903

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_dvd prime_in_exceptions verified_cofactors cofactorEnvelope
  from Erdos1052Z11Source127Without1783

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def smoothEnvelope : ℕ := 2 ^ 11 * 11 ^ 3

private def witness1783 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 17
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 19
  | 32 => 3
  | 44 => 3
  | 88 => 13
  | 121 => 5
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 256 => 5
  | 352 => 79
  | 484 => 23
  | 512 => 3
  | 704 => 3
  | 968 => 3
  | 1024 => 13
  | 1331 => 3
  | 1408 => 367
  | _ => 0

private def witness82903 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 11
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 23
  | 32 => 3
  | 44 => 3
  | _ => 0

private def cell (c : ℕ) (witness : ℕ → ℕ) (exceptions : Finset ℕ) (k : ℕ) : Bool :=
  let p := (2 * c) * k - 1
  if 0 < k ∧ k ∣ smoothEnvelope ∧ p ∉ exceptions then
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem smooth_source_cases {p c N : ℕ} {witness : ℕ → ℕ} {exceptions : Finset ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcop : Nat.Coprime 2 c)
    (hd : c ∣ p + 1) (hNc : N ≤ c) (hN : N ≤ 2663)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q)
    (certificate : (List.range N).all (cell c witness exceptions) = true) :
    p ∈ exceptions ∨ (2 * c) * N - 1 ≤ p := by
  by_cases hlo : (2 * c) * N - 1 ≤ p
  · exact Or.inr hlo
  left
  by_contra hExc
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hd2 hd
  have hkPos : 0 < k := by
    by_contra! hh
    have hk0 : k = 0 := by omega
    simp [hk0] at hk
  have hkLt : k < N := by
    by_contra! hh
    have hh' := Nat.mul_le_mul_left (2 * c) hh
    omega
  have hdK : k ∣ p + 1 := ⟨2 * c, hk.trans (Nat.mul_comm (2 * c) k)⟩
  have hkD : k ∣ smoothEnvelope := by
    refine supported_dvd hkPos (by omega) (by decide) (by decide) (by decide) ?_
    intro q hq hq2 hq11 hqk
    have hqLe := Nat.le_of_dvd hkPos hqk
    have hqGe := hmin q hq hq2 (by simpa using hq11) (hqk.trans hdK)
    omega
  have hrow := List.all_eq_true.mp certificate k (List.mem_range.mpr hkLt)
  have heq : (2 * c) * k - 1 = p := by rw [← hk, Nat.add_sub_cancel]
  have hcond := And.intro hkPos (And.intro hkD hExc)
  have hfactor : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond, heq] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 hp

/-- If 1783 is the least odd prime factor distinct from 11 of the
successor, its source is 228223 or at least 6358177. -/
theorem assigned_source1783_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1783 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1783 ≤ q) :
    p = 228223 ∨ 6358177 ≤ p := by
  have h := smooth_source_cases (N := 1783) (witness := witness1783) (exceptions := {228223})
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

/-- A simple prime whose least odd successor factor distinct from 11
is 82903 must be at least 10611583. -/
theorem assigned_source82903_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 82903 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 82903 ≤ q) :
    10611583 ≤ p := by
  have h := smooth_source_cases (N := 64) (witness := witness82903) (exceptions := ∅)
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.notMem_empty, false_or] using h

/-- When the least additional simple prime is at least 82903 and
452881 is absent, an assigned source of 127 must be at least 676147. -/
theorem assigned_source127_ge {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hMin : ∀ q ∈ P, q ∉ core → 82903 ≤ q) (hno452881 : 452881 ∉ P)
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
    have hqC : q ∈ core := by
      by_contra hOut
      have hlo := hMin q hqP hOut
      have hhi := Nat.le_of_dvd hkPos hqk
      omega
    have hqLo := hmin q hq hq2 (by simpa using hq11) hqd
    refine ⟨?_, fun hs => F6 q hq hq2 (by simpa using hq11) p hp (hs.trans hkD)⟩
    have hCases : q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 ∨ q = 1783 ∨ q = 1933 := by
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at hqC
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

end OMA.Erdos1052Z11SourceCutsAt82903
