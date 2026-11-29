import Erdos1052Z11RequiredThirdAfter87093247
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThirdDivisorAfter87093247

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11SecondAfter87093247 (coreWith870 second_of_balance)
open OMA.Erdos1052Z11RequiredThirdAfter87093247 (required_third_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private supported_interval_cases from Erdos1052Z11SieveAfter10307263
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime87093247 from Erdos1052Z11SourcesAt46137211

set_option maxRecDepth 16384

def coreWithBoth : Finset ℕ := insert 119002003 coreWith870

def candidates : Finset ℕ := {252706303, 253755391}

private theorem not_dvd_succ_of_four_mul {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hHi : p + 1 < 4 * c)
    (hComposite : ¬ Nat.Prime (2 * c - 1)) : ¬ c ∣ p + 1 := by
  intro hd
  have hd2 := two_dvd_succ (hp.odd_of_ne_two hp2)
  have hcop := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hd2 hd
  have hkTwo : k < 2 := by
    by_contra! h
    have htimes := Nat.mul_le_mul_left (2 * c) h
    rw [← hk] at htimes
    omega
  have hkPos : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    simp [hz] at hk
  have hkOne : k = 1 := by omega
  rw [hkOne, mul_one] at hk
  have hEq : p = 2 * c - 1 := by omega
  exact hComposite (hEq ▸ hp)

/-- After 87093247 and 119002003, the third exterior prime has two possible values. -/
theorem third_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h870 : 87093247 ∈ P) (hLeast : ∀ p ∈ P, p ∉ coreWith103 → 87093247 ≤ p) :
    ∃ p ∈ candidates, p ∈ P ∧ p ∉ coreWithBoth ∧ ∀ q ∈ P, q ∉ coreWithBoth → p ≤ q := by
  classical
  obtain ⟨h119, hSecond⟩ := second_of_balance hP E hm4 he4 hC h870 hLeast
  have hthird : ∃ q ∈ P, q ∉ coreWithBoth ∧ q < 253755392 := by
    rcases required_third_of_balance hP E hm4 he4 hC h870 h119 hLeast with h252 | h253
    · exact ⟨252706303, h252, by decide, by decide⟩
    · exact ⟨253755391, h253, by decide, by decide⟩
  obtain ⟨q, hq, hqout, hqHi⟩ := hthird
  have hex : ∃ p, p ∈ P ∧ p ∉ coreWithBoth := ⟨q, hq, hqout⟩
  let p := Nat.find hex
  obtain ⟨hp, hpout⟩ := Nat.find_spec hex
  have hmin (r : ℕ) (hr : r ∈ P) (hro : r ∉ coreWithBoth) : p ≤ r :=
    Nat.find_min' hex ⟨hr, hro⟩
  have hpHi := (hmin q hq hqout).trans_lt hqHi
  have hp870 : p ∉ coreWith870 := fun hx => hpout (Finset.mem_insert_of_mem hx)
  have hpCore : p ∉ coreWith103 := fun hx => hp870 (Finset.mem_insert_of_mem hx)
  have hpNe119 : p ≠ 119002003 := fun hx => hpout (Finset.mem_insert.mpr (Or.inl hx))
  have hpLo := lt_of_le_of_ne (hSecond p hp hp870) hpNe119.symm
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    have hcP := (facts hP (supported_eleven (e := e)) E).1 c hc hc2
      (by simpa using hc11) p hp hcd
    have hcSmall := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hcd
    have hcLt : c < p := by have := hc.two_le; omega
    have hcSet : c ∈ coreWithBoth := by
      by_contra hx
      exact (not_le_of_gt hcLt) (hmin c hcP hx)
    rcases Finset.mem_insert.mp hcSet with rfl | hc870
    · have hComposite : ¬ Nat.Prime (2 * 119002003 - 1) :=
        Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 238004005) (by decide) (by decide)
      exact (not_dvd_succ_of_four_mul (hP p hp).1 (hP p hp).2 hc hc2 (by omega) hComposite hcd).elim
    · rcases Finset.mem_insert.mp hc870 with rfl | hcore
      · have hComposite : ¬ Nat.Prime (2 * 87093247 - 1) :=
          Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 174186493) (by decide) (by decide)
        exact (not_dvd_succ_of_four_mul (hP p hp).1 (hP p hp).2 hc hc2 (by omega) hComposite hcd).elim
      · exact hcore
  have hCases := supported_interval_cases hP E hm4 he4 hC hp hpCore hFactors (by omega) (by omega)
  have hChecked : ∀ r ∈ insert 46137211 OMA.Erdos1052Z11SieveAfter10307263.candidates,
      119002003 < r → r < 253755392 → r ∈ candidates := by decide
  exact ⟨p, hChecked p hCases hpLo hpHi, hp, hpout, hmin⟩

/-- The third least exterior simple divisor of the integer is 252706303 or 253755391. -/
theorem third_divisor_cases {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h870 : 87093247 ∣ n)
    (hLeast : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWith103 → 87093247 ≤ q) :
    ∃ p ∈ candidates, p.Prime ∧ p ∣ n ∧ p ∉ coreWithBoth ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWithBoth → p ≤ q := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  have hpd {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hC : coreWith103 ⊆ P := by
    intro q hq
    obtain ⟨hqPrime, hq2, hq11⟩ := core_primes q hq
    exact hmem hqPrime hq2 hq11 (hD q hq)
  have hlo (q : ℕ) (hq : q ∈ P) (hqo : q ∉ coreWith103) : 87093247 ≤ q := by
    have hq11 : q ≠ 11 := by simpa using (Finset.mem_filter.mp hq).2
    exact hLeast q (hP q hq).1 (hP q hq).2 hq11 (hpd hq) hqo
  obtain ⟨p, hcase, hp, hout, hnext⟩ := third_cases_of_balance hP E hm4 he4 hC
    (hmem prime87093247 (by decide) (by decide) h870) hlo
  refine ⟨p, hcase, (hP p hp).1, hpd hp, hout, ?_⟩
  intro q hq hq2 hq11 hqd hqo
  exact hnext q (hmem hq hq2 hq11 hqd) hqo

end OMA.Erdos1052Z11ThirdDivisorAfter87093247
