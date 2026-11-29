import Erdos1052Z11NextUpperAfter7496191
import Erdos1052Z11Required7496191After2704591
import Erdos1052Z11Required46137211Without10307263
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NextMinimumAfter29212543

open scoped BigOperators
open OMA.Erdos1052Z11After1048573At493567Third (core extendedCore required_1331923_of_balance)
open OMA.Erdos1052Z11SourceAfter2704591 (core2704591)
open OMA.Erdos1052Z11Required7496191After2704591 (required_7496191_without_5409181_of_balance)
open OMA.Erdos1052Z11NextUpperAfter7496191 (coreWith749 assigned_source7496191_ge)
open OMA.Erdos1052Z11Required46137211Without10307263 (required_46137211_of_balance)
open OMA.Erdos1052Z11DeepSource1933At493567Third (assigned_source1933_cases_deep)
open OMA.Erdos1052Z11DeepSourcesFor7496191
  (assigned_source228223_cases assigned_source493567_cases
    assigned_source1048573_cases assigned_source1331923_ge assigned_source2704591_cases
    assigned_source29212543_ge)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The core after adding 29212543 to the core with 7496191. -/
def coreWith292 : Finset ℕ := insert 29212543 coreWith749

/-- The possible least simple primes outside that core. -/
def candidates : Finset ℕ := {29938303, 46137211}

private def witness : ℕ → ℕ
  | 29984767 => 1399
  | 31719423 => 3
  | 33554431 => 31
  | 38974341 => 3
  | 41229055 => 5
  | 43614207 => 3
  | _ => 0

private def cell (p : ℕ) : Bool :=
  if 29212543 < p ∧ p < 46137212 then
    let d := witness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def row (a : ℕ) : Bool := (List.range 8).all fun b => cell (2 ^ a * 11 ^ b - 1)

private theorem checked (a : Fin 26) : row a = true := by
  fin_cases a <;> decide +kernel

private theorem no_leaf_in_range {p : ℕ} (hPrime : p.Prime)
    (hLo : 29212543 < p) (hHi : p < 46137212)
    (hOnly : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q = 11) : False := by
  obtain ⟨a, b, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero p) hOnly
  change p + 1 = 2 ^ a * 11 ^ b at hform
  have ha : a < 26 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hle : 2 ^ a ≤ p + 1 := by
      rw [hform]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by decide : ¬ 2 ^ 26 ≤ 46137212)
      (hpow.trans (hle.trans (Nat.succ_le_of_lt hHi)))
  have hb : b < 8 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    have hle : 11 ^ b ≤ p + 1 := by
      rw [hform]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    exact (by decide : ¬ 11 ^ 8 ≤ 46137212)
      (hpow.trans (hle.trans (Nat.succ_le_of_lt hHi)))
  have hrow := checked ⟨a, ha⟩
  unfold row at hrow
  have hcell := List.all_eq_true.mp hrow b (List.mem_range.mpr hb)
  change cell (2 ^ a * 11 ^ b - 1) = true at hcell
  rw [← hform, Nat.add_sub_cancel] at hcell
  have hD : 1 < witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos (And.intro hLo hHi)] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hPrime

private theorem smaller_successor_factor {q p : ℕ} (hq : 2 ≤ q) (h : 2 * q ≤ p + 1) :
    q < p := by omega

/-- Once 29212543 is least outside the core with 7496191, the next least
additional prime is 29938303 or the forced divisor 46137211. -/
theorem least_further_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (h13 : 13 ∉ P)
    (hC : core ⊆ P) (h2704591 : 2704591 ∈ P) (hNo5409181 : 5409181 ∉ P)
    (h29212543 : 29212543 ∈ P) (hNo10307263 : 10307263 ∉ P)
    (hNext : ∀ q ∈ P, q ∉ coreWith749 → 29212543 ≤ q)
    (hThird : ∀ p ∈ P, p ∉ OMA.Erdos1052Z11SourceCutsAt30271Minimum.core →
      p ≠ 228223 → 493567 ≤ p) :
    ∃ p ∈ P, p ∉ coreWith292 ∧ p ∈ candidates ∧ ∀ q ∈ P, q ∉ coreWith292 → p ≤ q := by
  classical
  have h133 := required_1331923_of_balance hP E hm4 he4 h13 hC hThird
  have h749 := required_7496191_without_5409181_of_balance hP E hm4 he4 h13 hC
    h2704591 hNo5409181 hThird
  have hC20 : coreWith749 ⊆ P := Finset.insert_subset h749
    (Finset.insert_subset h2704591 (Finset.insert_subset h133 hC))
  have hC21 : coreWith292 ⊆ P := Finset.insert_subset h29212543 hC20
  have h461 := required_46137211_of_balance hP E hm4 he4 h13 hC h2704591 hNo5409181
    hNo10307263 hThird
  have h461Out : 46137211 ∉ coreWith292 := by decide
  have existsOutside : ∃ p, p ∈ P ∧ p ∉ coreWith292 := ⟨46137211, h461, h461Out⟩
  have hLeastExists : ∃ p : ℕ, (p ∈ P ∧ p ∉ coreWith292) ∧
      ∀ q ∈ P, q ∉ coreWith292 → p ≤ q :=
    ⟨Nat.find existsOutside, Nat.find_spec existsOutside,
      fun q hq hout => Nat.find_min' existsOutside ⟨hq, hout⟩⟩
  obtain ⟨p, ⟨hp, hpOut⟩, hMin⟩ := hLeastExists
  have hpHi : p < 46137212 := (hMin 46137211 h461 h461Out).trans_lt (by decide)
  have hpOutside : p ∉ coreWith749 := fun h => hpOut (Finset.mem_insert_of_mem h)
  have hpNe : p ≠ 29212543 := fun h => hpOut (h.symm ▸ (by decide : 29212543 ∈ coreWith292))
  have hpLo : 29212543 < p := lt_of_le_of_ne (hNext p hp hpOutside) hpNe.symm
  refine ⟨p, hp, hpOut, ?_, hMin⟩
  by_cases hfactors : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ≠ 11 ∧ c ∣ p + 1
  · have hLeastFactor : ∃ c : ℕ, (c.Prime ∧ c ≠ 2 ∧ c ≠ 11 ∧ c ∣ p + 1) ∧
        ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q :=
      ⟨Nat.find hfactors, Nat.find_spec hfactors, fun q hq hq2 hq11 hqd =>
        Nat.find_min' hfactors ⟨hq, hq2, by simpa using hq11, hqd⟩⟩
    obtain ⟨c, ⟨hcPrime, hc2, hc11, hcDvd⟩, hmin⟩ := hLeastFactor
    have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
      fun q hq hd => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
    obtain ⟨F1, _, F3, _, _, _, _, F8⟩ := facts hP hK E
    obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4
    have hcP := F1 c hcPrime hc2 (by simpa using hc11) p hp hcDvd
    have hcLt := smaller_successor_factor hcPrime.two_le
      (two_mul_le hcPrime hc2 (hP p hp).1 (hP p hp).2 hcDvd)
    have hcCore : c ∈ coreWith292 := by
      by_contra hcOut
      exact (not_lt_of_ge (hMin c hcP hcOut)) hcLt
    have used (q : ℕ) (hq : q ∈ coreWith292) (hqd : c ∣ q + 1) : False :=
      hpOut (F3 c hcPrime hc2 (by simpa using hc11) p hp q (hC21 hq) hcDvd hqd ▸ hq)
    change c ∈ coreWith292 at hcCore
    simp only [coreWith292, coreWith749, core2704591, extendedCore, core, OMA.Erdos1052Z11After493567Third.core,
      OMA.Erdos1052Z11SourceCutsAt30271Minimum.core, OMA.Erdos1052Z11Without240283.core,
      Finset.mem_insert, Finset.mem_singleton] at hcCore
    rcases hcCore with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ((by decide : ¬ 5141407567 < 46137212)
        ((assigned_source29212543_ge (hP p hp).1 (hP p hp).2 hcDvd hmin).trans_lt hpHi)).elim
    · exact ((by decide : ¬ 959512447 < 46137212)
        ((assigned_source7496191_ge (hP p hp).1 (hP p hp).2 hcDvd hmin).trans_lt hpHi)).elim
    · rcases assigned_source2704591_cases (hP p hp).1 (hP p hp).2 hcDvd hmin with rfl | rfl | hlo
      · exact (hNo5409181 hp).elim
      · exact ((by decide : ¬ 119002003 < 46137212) hpHi).elim
      · exact ((by decide : ¬ 346187647 < 46137212) (hlo.trans_lt hpHi)).elim
    · exact ((by decide : ¬ 1289301463 < 46137212)
        ((assigned_source1331923_ge (hP p hp).1 (hP p hp).2 hcDvd hmin).trans_lt hpHi)).elim
    · rcases assigned_source1048573_cases (hP p hp).1 (hP p hp).2 hcDvd hmin with rfl | hlo
      · decide
      · exact ((by decide : ¬ 268434687 < 46137212) (hlo.trans_lt hpHi)).elim
    · exact (used 1048573 (by decide) (by decide)).elim
    · rcases assigned_source493567_cases (hP p hp).1 (hP p hp).2 hcDvd hmin with rfl | hlo
      · exact ((by decide : ¬ 252706303 < 46137212) hpHi).elim
      · exact ((by decide : ¬ 2021650431 < 46137212) (hlo.trans_lt hpHi)).elim
    · exact (used 29212543 (by decide) (by decide)).elim
    · exact (used 1331923 (by decide) (by decide)).elim
    · exact (hpOut (h3 p hp hcDvd ▸ (by decide : 5 ∈ coreWith292))).elim
    · exact (h5 p hp hcDvd).elim
    · exact (used 223 (by decide) (by decide)).elim
    · exact (used 61 (by decide) (by decide)).elim
    · exact (used 30271 (by decide) (by decide)).elim
    · exact (F8 61 (by decide) (by decide) (by decide)
        (sixty_one_dvd_eleven_pow_add_one he4) p hp hcDvd).elim
    · exact (used 2704591 (by decide) (by decide)).elim
    · exact (used 1783 (by decide) (by decide)).elim
    · exact (used 493567 (by decide) (by decide)).elim
    · exact (used 1933 (by decide) (by decide)).elim
    · exact (used 228223 (by decide) (by decide)).elim
    · rcases assigned_source1933_cases_deep hP E hThird hp hcDvd hmin with rfl | hlo
      · decide
      · exact ((by decide : ¬ 87093247 < 46137212) (hlo.trans_lt hpHi)).elim
  · have hOnly (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqd : q ∣ p + 1) : q = 11 := by
      by_contra hn
      exact hfactors ⟨q, hq, hq2, hn, hqd⟩
    exact (no_leaf_in_range (hP p hp).1 hpLo hpHi hOnly).elim

end OMA.Erdos1052Z11NextMinimumAfter29212543
