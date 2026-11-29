import Erdos1052Z11NextUpperAfter7496191
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SourcesAfter7496191

open scoped BigOperators
open OMA.Erdos1052Z11NextUpperAfter7496191 (coreWith749 assigned_source7496191_ge)
open OMA.Erdos1052Z11DeepSourcesFor7496191
  (assigned_source29212543_ge assigned_source29938303_ge)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower from Erdos1052PrimeIndexCertificates
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private no_seed_of_odd_period from Erdos1052Z11SourceAfter2704591
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private small_mem_previous_core from Erdos1052Z11RefinedSourcesAt493567Third
open private assigned_large_source_ge from Erdos1052Z11CloseWithout228223At240283

set_option maxRecDepth 16384
set_option maxHeartbeats 500000

/-- The newly required leaf and the three alternatives for the next least simple prime. -/
def targets : Finset ℕ := {7496191, 10307263, 29212543, 29938303}

private def period : ℕ → ℕ
  | 7496191 => 83291
  | 10307263 => 5153631
  | 29212543 => 14606271
  | 29938303 => 14969151
  | _ => 0

private def cofactorLimit : ℕ → ℕ
  | 7496191 => 64
  | 10307263 => 22
  | 29212543 => 88
  | 29938303 => 88
  | _ => 0

/-- Lower bounds for the unique simple source of each target. -/
def sourceLowerBound (q : ℕ) : ℕ := 2 * q * cofactorLimit q - 1

theorem sourceLowerBound_values :
    sourceLowerBound 7496191 = 959512447 ∧
    sourceLowerBound 10307263 = 453519571 ∧
    sourceLowerBound 29212543 = 5141407567 ∧
    sourceLowerBound 29938303 = 5269141327 := by decide +kernel

private theorem checked_periods : ∀ q ∈ targets,
    Odd (period q) ∧ period q < 2 ^ 24 ∧
    squarePower q 2 24 (period q) = 1 ∧ squarePower q 11 24 (period q) = 1 := by
  decide +kernel

/-- Both seed terms have odd periods modulo every listed prime, so its simple source exists
and is unique when it divides the candidate. -/
theorem unique_source_of_balance {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hq : q ∈ P) (hqTarget : q ∈ targets) : ∃! p : ℕ, p ∈ P ∧ q ∣ p + 1 := by
  have hLarge : ∀ q ∈ targets, 30272 < q := by decide
  have hqLarge := hLarge q hqTarget
  have hq2 : q ≠ 2 := ne_of_gt ((by decide : 2 ≤ 30272).trans_lt hqLarge)
  have hq11 : q ∉ ({11} : Finset ℕ) := by
    simpa using ne_of_gt ((by decide : 11 ≤ 30272).trans_lt hqLarge)
  have hqPrime := (hP q hq).1
  obtain ⟨hodd, hfuel, htwo, heleven⟩ := checked_periods q hqTarget
  have hNoTwo : ¬ q ∣ 2 ^ m + 1 :=
    no_seed_of_odd_period (a := 2) (by omega) hodd hfuel htwo
  have hNoEleven : ¬ q ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm]
    exact no_seed_of_odd_period (a := 11) (by omega) hodd hfuel heleven
  have hd : q ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
  have hd' := (hqPrime.dvd_mul.mp hd).resolve_left
    (fun h => (hqPrime.dvd_mul.mp h).elim hNoTwo hNoEleven)
  obtain ⟨p, hp, hs⟩ := (hqPrime.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hd'
  refine ⟨p, ⟨hp, hs⟩, ?_⟩
  intro r hr
  exact (facts hP (supported_eleven (e := e)) E).2.2.1 q hqPrime hq2 hq11 r hr.1 p hp hr.2 hs

/-- A simple source of any listed prime is at least the corresponding lower bound. -/
theorem source_ge_of_balance {m e c p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith749 ⊆ P)
    (hThird : ∀ q ∈ P, q ∉ OMA.Erdos1052Z11SourceCutsAt30271Minimum.core →
      q ≠ 228223 → 493567 ≤ q)
    (hcP : c ∈ P) (hcTarget : c ∈ targets) (hp : p ∈ P) (hd : c ∣ p + 1) :
    sourceLowerBound c ≤ p := by
  by_contra! hLow
  have hLarge : ∀ q ∈ targets, 30272 < q ∧ cofactorLimit q ≤ 88 ∧
      sourceLowerBound q + 1 = (2 * q) * cofactorLimit q := by decide
  obtain ⟨hcLarge, hcLimit, hcForm⟩ := hLarge c hcTarget
  have hcPrime := (hP c hcP).1
  have hc2 := (hP c hcP).2
  have hpPrime := (hP p hp).1
  have hp2 := (hP p hp).2
  have hpTwo := two_dvd_succ (hpPrime.odd_of_ne_two hp2)
  have hCop := (Nat.coprime_primes Nat.prime_two hcPrime).mpr (Ne.symm hc2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hCop hpTwo hd
  have hkPos : 0 < k := Nat.pos_of_ne_zero (fun hk0 =>
    Nat.succ_ne_zero p (hk.trans (by simp [hk0])))
  have hkHi : k < cofactorLimit c := by
    by_contra! h
    have hprod := Nat.mul_le_mul_left (2 * c) h
    rw [← hcForm, ← hk] at hprod
    exact (not_le_of_gt hLow) (Nat.le_of_succ_le_succ hprod)
  obtain ⟨F1, _, F3, _, _, _, _, F8⟩ := facts hP (supported_eleven (e := e)) E
  obtain ⟨_, _, h5, _⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4
  have hmin (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ∉ ({11} : Finset ℕ))
      (hqd : q ∣ p + 1) : c ≤ q := by
    by_contra! hqLt
    have hqMul : q ∣ (2 * c) * k := hk ▸ hqd
    have hqNoMul : ¬ q ∣ 2 * c := by
      intro hn
      rcases hq.dvd_mul.mp hn with hn | hn
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hn)
      · exact (ne_of_lt hqLt) ((Nat.prime_dvd_prime_iff_eq hq hcPrime).mp hn)
    have hqk := (hq.dvd_mul.mp hqMul).resolve_left hqNoMul
    have hqSmall := (Nat.le_of_dvd hkPos hqk).trans_lt (hkHi.trans_le hcLimit)
    have hqP := F1 q hq hq2 hq11 p hp hqd
    have hqC := small_mem_previous_core hThird hqP (hqSmall.trans (by decide))
    have hallowed : ∀ q ∈ OMA.Erdos1052Z11Without240283.core, q < 88 →
        q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 := by decide
    have used (r : ℕ) (hr : r ∈ coreWith749) (hrd : q ∣ r + 1) (hrLt : r + 1 < c) : False := by
      have heq := F3 q hq hq2 hq11 p hp r (hC hr) hqd hrd
      exact (not_le_of_gt hrLt) (Nat.le_of_dvd (Nat.succ_pos _) (heq ▸ hd))
    rcases hallowed q hqC hqSmall with rfl | rfl | rfl | rfl | rfl | rfl
    · exact used 5 (by decide) (by decide) ((by decide : 5 + 1 ≤ 30272).trans_lt hcLarge)
    · exact h5 p hp hqd
    · exact used 223 (by decide) (by decide) ((by decide : 223 + 1 ≤ 30272).trans_lt hcLarge)
    · exact used 61 (by decide) (by decide) ((by decide : 61 + 1 ≤ 30272).trans_lt hcLarge)
    · exact used 30271 (by decide) (by decide) ((by decide : 30271 + 1 ≤ 30272).trans_lt hcLarge)
    · exact F8 61 (by decide) (by decide) (by decide)
        (sixty_one_dvd_eleven_pow_add_one he4) p hp hqd
  have hBound : sourceLowerBound c ≤ p := by
    simp only [targets, Finset.mem_insert, Finset.mem_singleton] at hcTarget
    rcases hcTarget with rfl | rfl | rfl | rfl
    · exact assigned_source7496191_ge hpPrime hp2 hd hmin
    · exact assigned_large_source_ge hpPrime hp2 (Or.inr rfl) hd (fun q hq hq2 hq11 hqd =>
        hmin q hq hq2 (by simpa using hq11) hqd)
    · exact assigned_source29212543_ge hpPrime hp2 hd hmin
    · exact assigned_source29938303_ge hpPrime hp2 hd hmin
  exact (not_le_of_gt hLow) hBound

/-- The unique simple source exists and satisfies the numerical lower bound. -/
theorem unique_source_ge_of_balance {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith749 ⊆ P)
    (hThird : ∀ p ∈ P, p ∉ OMA.Erdos1052Z11SourceCutsAt30271Minimum.core →
      p ≠ 228223 → 493567 ≤ p)
    (hq : q ∈ P) (hqTarget : q ∈ targets) :
    ∃! p : ℕ, p ∈ P ∧ q ∣ p + 1 ∧ sourceLowerBound q ≤ p := by
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := unique_source_of_balance hP E hq hqTarget
  refine ⟨p, ⟨hp, hd, source_ge_of_balance hP E hm4 he4 hC hThird hq hqTarget hp hd⟩, ?_⟩
  intro r hr
  exact hu r ⟨hr.1, hr.2.1⟩

end OMA.Erdos1052Z11SourcesAfter7496191
