import Erdos1052Z11SieveAfter10307263
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11IntervalAfter119002003

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private supported_interval_cases from Erdos1052Z11SieveAfter10307263

set_option maxRecDepth 16384

def coreWith119 : Finset ℕ := insert 119002003 coreWith103

def candidates : Finset ℕ := {252706303, 253755391}

/-- In this interval a prime following the least additional prime can only
have its odd successor factors away from 11 in the original core. -/
theorem least_cases_above_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hbLow : 77948683 ≤ b) (hbComposite : ¬ Nat.Prime (2 * b - 1))
    (hLeast : ∀ p ∈ P, p ∉ coreWith103 → b ≤ p)
    (hSmall : ∃ p ∈ P, p ∉ insert b coreWith103 ∧ p < 253755392) :
    ∃ p ∈ OMA.Erdos1052Z11SieveAfter10307263.candidates.filter (fun q => b < q ∧ q < 253755392),
      p ∈ P ∧ p ∉ insert b coreWith103 ∧ ∀ q ∈ P, q ∉ insert b coreWith103 → p ≤ q := by
  classical
  obtain ⟨q, hq, hqOut, hqHi⟩ := hSmall
  have hex : ∃ p, p ∈ P ∧ p ∉ insert b coreWith103 := ⟨q, hq, hqOut⟩
  let p := Nat.find hex
  obtain ⟨hp, hpout⟩ := Nat.find_spec hex
  have hmin (r : ℕ) (hr : r ∈ P) (hrout : r ∉ insert b coreWith103) : p ≤ r :=
    Nat.find_min' hex ⟨hr, hrout⟩
  have hupper : p < 253755392 := (hmin q hq hqOut).trans_lt hqHi
  have hpC : p ∉ coreWith103 := fun h => hpout (Finset.mem_insert_of_mem h)
  have hpne : p ≠ b := fun h => hpout (Finset.mem_insert.mpr (Or.inl h))
  have hlo : b < p := lt_of_le_of_ne (hLeast p hp hpC) hpne.symm
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    have hcP := (facts hP (supported_eleven (e := e)) E).1 c hc hc2
      (by simpa using hc11) p hp hcd
    have hcLt : c < p := by
      have htwice := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hcd
      have hcLo := hc.two_le
      omega
    have hcCore : c ∈ insert b coreWith103 := by
      by_contra hn
      exact (not_le_of_gt hcLt) (hmin c hcP hn)
    rcases Finset.mem_insert.mp hcCore with hcb | h
    · subst c
      have hd2 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
      have hcop := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
      obtain ⟨k, hEq⟩ := hcop.mul_dvd_of_dvd_of_dvd hd2 hcd
      have hkTwo : k < 2 := by
        by_contra! h
        have hh := Nat.mul_le_mul_left (2 * b) h
        rw [← hEq] at hh
        omega
      have hkPos : 0 < k := by
        by_contra! h
        have hz : k = 0 := by omega
        simp [hz] at hEq
      have hkOne : k = 1 := by omega
      rw [hkOne, mul_one] at hEq
      have hpEq : p = 2 * b - 1 := by omega
      exact (hbComposite (hpEq ▸ (hP p hp).1)).elim
    · exact h
  have hmem := supported_interval_cases hP E hm4 he4 hC hp hpC hFactors
    (((by decide : 30523381 ≤ 77948683).trans hbLow).trans hlo.le) (hupper.trans (by decide))
  have hc := (Finset.mem_insert.mp hmem).resolve_left (fun heq => by omega)
  exact ⟨p, Finset.mem_filter.mpr ⟨hc, hlo, hupper⟩, hp, hpout, hmin⟩

/-- At the minimum 119002003, a following least prime within the interval
belongs to the two listed cases. -/
theorem least_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hLeast : ∀ p ∈ P, p ∉ coreWith103 → 119002003 ≤ p)
    (hSmall : ∃ p ∈ P, p ∉ coreWith119 ∧ p < 253755392) :
    ∃ p ∈ candidates, p ∈ P ∧ p ∉ coreWith119 ∧ ∀ q ∈ P, q ∉ coreWith119 → p ≤ q := by
  have hcomp : ¬ Nat.Prime (2 * 119002003 - 1) :=
    Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 238004005) (by decide) (by decide)
  have hcases := least_cases_above_of_balance hP E hm4 he4 hC (by decide) hcomp hLeast hSmall
  have hset : OMA.Erdos1052Z11SieveAfter10307263.candidates.filter
      (fun q => 119002003 < q ∧ q < 253755392) = candidates := by decide
  rwa [hset] at hcases

end OMA.Erdos1052Z11IntervalAfter119002003
