import Erdos1052Z11Source43After223
import Erdos1052Z11At166237Bounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source43Refinement

open scoped BigOperators
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open OMA.Erdos1052Z11Branch223Sieve
  (branchCore branch223_cutoffs_of_balance successorEnvelope successor_dvd_envelope_of_supported)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384

private def factorForCofactor : ℕ → ℕ
  | 446 => 3
  | 482 => 3
  | 484 => 107
  | 508 => 7
  | 512 => 3
  | 704 => 3
  | 892 => 41
  | _ => 0

private def cell (k : ℕ) : Bool :=
  let p := 86 * k - 1
  let d := factorForCofactor k
  if 352 ≤ k ∧ k ∣ successorEnvelope ∧ ¬ 43 ∣ k ∧ k ≠ 352 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checked : (List.range 964).all cell = true := by decide +kernel

private theorem sieve {p k : ℕ} (hp : p.Prime) (heq : p + 1 = 86 * k)
    (hlo : 352 ≤ k) (hhi : k < 964) (hd : k ∣ successorEnvelope) (h43 : ¬ 43 ∣ k) :
    p = 30271 := by
  by_contra hne
  have hk : k ≠ 352 := fun eq => hne (by omega)
  have hcond := And.intro hlo (And.intro hd (And.intro h43 hk))
  have hcell := List.all_eq_true.mp checked k (List.mem_range.mpr hhi)
  have hpeq : 86 * k - 1 = p := by omega
  have hfactor : 1 < factorForCofactor k ∧ factorForCofactor k < p ∧ factorForCofactor k ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hcond, hpeq] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 hp

/-- The next two intervals for simple sources of 43 when 223 is present. -/
theorem source43_cases {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : m % 4 = 2) (he : e % 4 = 2)
    (h223 : 223 ∈ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hp : p ∈ P) (hd : 43 ∣ p + 1) : p = 5503 ∨ p = 30271 ∨ 82903 ≤ p := by
  rcases OMA.Erdos1052Z11Source43After223.source43_cases hP hm he h223 E hp hd with h5503 | hlo
  · exact Or.inl h5503
  by_cases hlarge : 82903 ≤ p
  · exact Or.inr (Or.inr hlarge)
  refine Or.inr (Or.inl ?_)
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun _ hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, F7, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP hz (by decide) E hm
  have h61d := sixty_one_dvd_eleven_pow_add_one he
  have h61 := F7 61 (by decide) (by decide) (by decide) h61d
  obtain ⟨k, hk⟩ := twice_dvd (hP p hp).1 (hP p hp).2 (by decide) hd
  have heq : p + 1 = 86 * k := hk
  have hklo : 352 ≤ k := by omega
  have hkhi : k < 964 := by omega
  have hkpos : 0 < k := by omega
  have hkd : k ∣ p + 1 := ⟨86, by omega⟩
  have hno43 : ¬ 43 ∣ k := by
    rintro ⟨a, ha⟩
    exact F6 43 (by decide) (by decide) (by decide) p hp ⟨2 * a, by omega⟩
  refine sieve (hP p hp).1 heq hklo hkhi ?_ hno43
  refine successor_dvd_envelope_of_supported hkpos (by omega) ?_
  intro q hq hqk
  by_cases hq2 : q = 2
  · exact Or.inl hq2
  by_cases hq11 : q = 11
  · exact Or.inr (Or.inl hq11)
  have hqd := hqk.trans hkd
  have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
  have hqC : q ∈ branchCore := by
    by_contra hno
    have hlarge := (branch223_cutoffs_of_balance hP hm he h223 E).1 q hqP hno
    have := Nat.le_of_dvd hkpos hqk
    omega
  have hcases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨
      q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 := by simpa [branchCore] using hqC
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := h3 p hp hqd
    omega
  · exact (h5 p hp hqd).elim
  · have := F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hqd (by decide)
    omega
  · have := F3 31 (by decide) (by decide) (by decide) p hp 61 h61 hqd (by decide)
    omega
  · decide
  · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hqd).elim
  · decide
  · decide
  · decide
  · decide

end OMA.Erdos1052Z11Source43Refinement
