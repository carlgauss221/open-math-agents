import Erdos1052Z11LeastAfter119002003
import Erdos1052Z11RequiredPairAfter119002003
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11OrderedPairAfter119002003

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11IntervalAfter119002003 (coreWith119 candidates)
open OMA.Erdos1052Z11SieveAfter10307263 (source1933_cases_above_87093247_of_balance)
open OMA.Erdos1052Z11RequiredPairAfter119002003
  (required_252706303_of_balance required_253755391_of_balance)
open OMA.Erdos1052Z11RequiredExponents (valuation_lower_bounds_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private supported_interval_cases from Erdos1052Z11SieveAfter10307263
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime119002003 from Erdos1052Z11LeastAfter119002003

set_option maxRecDepth 16384

def coreWith252 : Finset ℕ := insert 252706303 coreWith119

def coreWith253 : Finset ℕ := insert 253755391 coreWith252

/-- At minimum 119002003 the next two exterior primes are forced in order. -/
theorem ordered_pair_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h119 : 119002003 ∈ P) (hLeast : ∀ p ∈ P, p ∉ coreWith103 → 119002003 ≤ p) :
    252706303 ∈ P ∧ 253755391 ∈ P ∧
      (∀ p ∈ P, p ∉ coreWith119 → 252706303 ≤ p) ∧
      (∀ p ∈ P, p ∉ coreWith252 → 253755391 ≤ p) := by
  have hSource (p : ℕ) (hp : p ∈ P) (hd : 1933 ∣ p + 1) :
      p = 348372991 ∨ 2100000000 ≤ p :=
    source1933_cases_above_87093247_of_balance hP E hm4 he4 hC
      (fun q hq hout => (by decide : 87093248 ≤ 119002003).trans (hLeast q hq hout)) hp hd
  have h252 := required_252706303_of_balance hP E hm4 he4 hC h119 hLeast hSource
  have h253 := required_253755391_of_balance hP E hm4 he4 hC h119 hLeast hSource
  obtain ⟨least, hcase, _, _, hl⟩ :=
    OMA.Erdos1052Z11LeastAfter119002003.least_cases_of_balance hP E hm4 he4 hC h119 hLeast
  have hcase' : least = 252706303 ∨ least = 253755391 := by
    simpa only [candidates, Finset.mem_insert, Finset.mem_singleton] using hcase
  have hl252 := hl 252706303 h252 (by decide)
  have heq : least = 252706303 := hcase'.resolve_right (fun hh => by omega)
  rw [heq] at hl
  refine ⟨h252, h253, hl, ?_⟩
  intro p hp hout
  have hp119 : p ∉ coreWith119 := fun hh => hout (Finset.mem_insert_of_mem hh)
  have hpCore : p ∉ coreWith103 := fun hh => hp119 (Finset.mem_insert_of_mem hh)
  have hp252 : p ≠ 252706303 := fun hh => hout (Finset.mem_insert.mpr (Or.inl hh))
  have hpLo := hl p hp hp119
  by_contra! hpHi
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    by_contra hcOut
    have hcP := (facts hP (supported_eleven (e := e)) E).1 c hc hc2
      (by simpa using hc11) p hp hcd
    have hcSmall := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hcd
    have hc119 : c = 119002003 := by
      by_contra hn
      have hco : c ∉ coreWith119 := by
        intro hh
        exact (Finset.mem_insert.mp hh).elim hn hcOut
      have hcl := hl c hcP hco
      omega
    subst c
    have hd2 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
    obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 2 119002003).mul_dvd_of_dvd_of_dvd hd2 hcd
    change p + 1 = 238004006 * k at hk
    omega
  have hmem := supported_interval_cases hP E hm4 he4 hC hp hpCore hFactors
    (by omega) (by omega)
  have hchecked : ∀ q ∈ insert 46137211 OMA.Erdos1052Z11SieveAfter10307263.candidates,
      252706303 < q → 253755391 ≤ q := by decide
  exact (not_le_of_gt hpHi) (hchecked p hmem (by omega))

/-- The three additional primes raise the lower bounds on the two seed exponents. -/
theorem exponent_bounds_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (h11 : 11 ∉ P) (hC : coreWith253 ⊆ P) :
    134 ≤ m ∧ 22 ≤ e := by
  have hsubset := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q + 1) hC
  have hProd : ∏ q ∈ coreWith253, (q + 1) =
      ((253755391 + 1) * ((252706303 + 1) * (119002003 + 1))) *
        ∏ q ∈ coreWith103, (q + 1) := by
    rw [coreWith253, Finset.prod_insert (by decide), coreWith252, Finset.prod_insert (by decide),
      coreWith119, Finset.prod_insert (by decide)]
    simp only [mul_assoc]
  have hPrimTwo : 2 ^ 99 ∣ ∏ q ∈ coreWith103, (q + 1) := by decide +kernel
  have hPrimEleven : 11 ^ 19 ∣ ∏ q ∈ coreWith103, (q + 1) := by decide +kernel
  have hExtraTwo : 2 ^ 32 ∣ (253755391 + 1) * ((252706303 + 1) * (119002003 + 1)) :=
    by decide +kernel
  have hExtraEleven : 11 ^ 3 ∣ (253755391 + 1) * ((252706303 + 1) * (119002003 + 1)) :=
    by decide +kernel
  have hTwo : 2 ^ 131 ∣ ∏ q ∈ coreWith253, (q + 1) := by
    rw [hProd, show 131 = 32 + 99 by rfl, pow_add]
    exact mul_dvd_mul hExtraTwo hPrimTwo
  have hEleven : 11 ^ 22 ∣ ∏ q ∈ coreWith253, (q + 1) := by
    rw [hProd, show 22 = 3 + 19 by rfl, pow_add]
    exact mul_dvd_mul hExtraEleven hPrimEleven
  obtain ⟨hm, he⟩ := valuation_lower_bounds_of_balance hP E h11
    (hTwo.trans hsubset) (hEleven.trans hsubset)
  have hm' : 134 ≤ m := by
    clear hP E h11 hC hsubset hProd hPrimTwo hPrimEleven hExtraTwo hExtraEleven hTwo hEleven he
    omega
  exact ⟨hm', he⟩

/-- The divisibility, order and valuation bounds hold directly for a unitary-perfect integer. -/
theorem ordered_divisors_and_valuation_bounds {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h119 : 119002003 ∣ n)
    (hLeast : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWith103 → 119002003 ≤ q) :
    252706303 ∣ n ∧ 253755391 ∣ n ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith119 → 252706303 ≤ q) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith252 → 253755391 ≤ q) ∧
    134 ≤ padicValNat 2 n ∧ 22 ≤ n.factorization 11 := by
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
  have hmin (q : ℕ) (hq : q ∈ P) (hqo : q ∉ coreWith103) : 119002003 ≤ q := by
    have hq11 : q ≠ 11 := by simpa using (Finset.mem_filter.mp hq).2
    exact hLeast q (hP q hq).1 (hP q hq).2 hq11 (hpd hq) hqo
  have h119P := hmem prime119002003 (by decide) (by decide) h119
  obtain ⟨h252, h253, hmin252, hmin253⟩ := ordered_pair_of_balance hP E hm4 he4 hC h119P hmin
  have hC' : coreWith253 ⊆ P := by
    intro q hq
    simp only [coreWith253, coreWith252, coreWith119, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | rfl | hq
    · exact h253
    · exact h252
    · exact h119P
    · exact hC hq
  have h11 : 11 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (by decide)
  refine ⟨hpd h252, hpd h253, ?_, ?_, exponent_bounds_of_balance hP E hm4 h11 hC'⟩
  · intro q hq hq2 hq11 hd hout
    exact hmin252 q (hmem hq hq2 hq11 hd) hout
  · intro q hq hq2 hq11 hd hout
    exact hmin253 q (hmem hq hq2 hq11 hd) hout

end OMA.Erdos1052Z11OrderedPairAfter119002003
