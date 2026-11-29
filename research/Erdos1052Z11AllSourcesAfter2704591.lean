import Erdos1052Z11SourceAfter2704591
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11AllSourcesAfter2704591

open scoped BigOperators
open OMA.Erdos1052Z11SourceAfter2704591 (core2704591 source_exists_unique assigned_source2704591_cases)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private small_mem_previous_core from Erdos1052Z11RefinedSourcesAt493567Third

private abbrev firstCore := OMA.Erdos1052Z11SourceCutsAt30271Minimum.core

set_option maxRecDepth 4096
set_option maxHeartbeats 150000

/-- Under the 493567 third-prime conditions the unique source of 2704591 is either 5409181 or large. -/
theorem source_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hC : core2704591 ⊆ P)
    (hThird : ∀ p ∈ P, p ∉ firstCore → p ≠ 228223 → 493567 ≤ p) :
    ∃! p : ℕ, p ∈ P ∧ 2704591 ∣ p + 1 ∧ (p = 5409181 ∨ 119002003 ≤ p) := by
  have h270 : 2704591 ∈ P := hC (by decide)
  obtain ⟨p, ⟨hp, hpd⟩, hUniq⟩ := source_exists_unique hP E h270
  refine ⟨p, ⟨hp, hpd, ?_⟩, fun r hr => hUniq r ⟨hr.1, hr.2.1⟩⟩
  by_cases hFar : 119002003 ≤ p
  · exact Or.inr hFar
  have hlt : p < 119002003 := lt_of_not_ge hFar
  have hd2 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 2704591) hd2 hpd
  change p + 1 = 5409182 * k at hk
  have hkPos : 0 < k := Nat.pos_of_ne_zero (fun hk0 =>
    Nat.succ_ne_zero p (hk.trans (by simp [hk0])))
  have hkLt : k < 22 := by
    by_contra! hlarge
    have hh : 119002004 ≤ 5409182 * k := Nat.mul_le_mul_left 5409182 hlarge
    rw [← hk] at hh
    exact (not_le_of_gt hlt) (Nat.le_of_succ_le_succ hh)
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4
  have h223 : 223 ∈ P := hC (by decide)
  have hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) →
      q ∣ p + 1 → 2704591 ≤ q := by
    intro q hq hq2 hq11 hqd
    by_contra! hqLt
    have hqdMul : q ∣ (2 * 2704591) * k := hk ▸ hqd
    have hqd' : ¬ q ∣ 2 * 2704591 := by
      intro h
      rcases hq.dvd_mul.mp h with h | h
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
      · exact (ne_of_lt hqLt) ((Nat.prime_dvd_prime_iff_eq hq (hP 2704591 h270).1).mp h)
    have hqk := (hq.dvd_mul.mp hqdMul).resolve_left hqd'
    have hqSmall := (Nat.le_of_dvd hkPos hqk).trans_lt hkLt
    have hqP := F1 q hq hq2 hq11 p hp hqd
    have hqC := small_mem_previous_core hThird hqP (hqSmall.trans (by decide))
    have allowed : ∀ q ∈ OMA.Erdos1052Z11Without240283.core, q < 22 →
        q = 3 ∨ q = 5 ∨ q = 7 := by decide
    have hCases := allowed q hqC hqSmall
    rcases hCases with rfl | rfl | rfl
    · exact (by decide : ¬ 2704591 ∣ 5 + 1) (h3 p hp hqd ▸ hpd)
    · exact h5 p hp hqd
    · have eq := F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hqd (by decide)
      exact (by decide : ¬ 2704591 ∣ 223 + 1) (eq ▸ hpd)
  exact assigned_source2704591_cases (hP p hp).1 (hP p hp).2 hpd hmin

end OMA.Erdos1052Z11AllSourcesAfter2704591
