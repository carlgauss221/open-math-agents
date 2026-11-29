import Erdos1052Z11Without240283
import Erdos1052Z11Source127Without1783
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source241WithLargeMinimum

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_dvd from Erdos1052Z11Source127Without1783

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def envelope : ℕ := 2 ^ 11 * 11 ^ 3 * 967

private def witness : ℕ → ℕ
  | 256 => 163
  | 352 => 13
  | 484 => 79
  | 512 => 3
  | 704 => 3
  | 967 => 89
  | 968 => 3
  | _ => 0

private def cell (k : ℕ) : Bool :=
  if 244 ≤ k ∧ k ∣ envelope then
    let p := 482 * k - 1
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem verified : (List.range 1024).all cell = true := by decide +kernel

/-- If every simple prime outside the 12-prime core is at least 117127,
an assigned source of 241 is at least 493567. -/
theorem assigned_source241_ge {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hMin : ∀ q ∈ P, q ∉ core → 117127 ≤ q)
    {p : ℕ} (hp : p ∈ P) (hd : 241 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 241 ≤ q) :
    493567 ≤ p := by
  by_contra! hlt
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, _, _, _, F6, _, _⟩ := facts hP hK E
  have hpNoCore : ∀ q ∈ core, ¬ 241 ∣ q + 1 := by decide
  have hpLo := hMin p hp (fun hOn => hpNoCore p hOn hd)
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 241) hd2 hd
  change p + 1 = 482 * k at hk
  have hkPos : 0 < k := by omega
  have hkLo : 244 ≤ k := by omega
  have hkLt : k < 1024 := by omega
  have hkD : k ∣ p + 1 := ⟨482, by omega⟩
  have hD : k ∣ envelope := by
    refine supported_dvd hkPos (by omega) (by decide) (by decide) (by decide) ?_
    intro q hq hq2 hq11 hqk
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqUpon := hmin q hq hq2 (by simpa using hq11) hqd
    have hqSize := Nat.le_of_dvd hkPos hqk
    have hqC : q ∈ core := by
      by_contra hOut
      have := hMin q hqP hOut
      omega
    have hCases : q = 241 ∨ q = 967 := by
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at hqC
      omega
    rcases hCases with rfl | rfl
    · obtain ⟨j, hj⟩ := hqk
      exact (F6 241 (by decide) (by decide) (by decide) p hp ⟨2 * j, by omega⟩).elim
    · exact ⟨by decide, fun hs => F6 967 (by decide) (by decide) (by decide) p hp (hs.trans hkD)⟩
  have hrow := List.all_eq_true.mp verified k (List.mem_range.mpr hkLt)
  have hEq : 482 * k - 1 = p := by omega
  have hcond := And.intro hkLo hD
  have hfactor : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond, hEq] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 (hP p hp).1

end OMA.Erdos1052Z11Source241WithLargeMinimum
