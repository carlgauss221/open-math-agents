import Erdos1052Z11RequiredPairAfter77948683
import Erdos1052Z11ThirdDivisorAfter87093247
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThreeSecondCasesAfter77948683

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11SecondAfter77948683 (coreWith779 second_cases_of_balance)
open OMA.Erdos1052Z11RequiredPairAfter77948683 (required_pair_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private supported_interval_cases from Erdos1052Z11SieveAfter10307263
open private not_dvd_succ_of_four_mul from Erdos1052Z11ThirdDivisorAfter87093247
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 from Erdos1052Z11SourcesAt46137211

set_option maxRecDepth 16384

def candidates : Finset ℕ := {87093247, 119002003, 252706303}

def coreWith252 : Finset ℕ := insert 252706303 coreWith779

/-- In the large second case, 252706303 and 253755391 occur in order. -/
theorem large_second_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P)
    (hFar : ∀ p ∈ P, p ∉ coreWith103 → p ≠ 77948683 → 252706303 ≤ p) :
    252706303 ∈ P ∧ 253755391 ∈ P ∧ ∀ p ∈ P, p ∉ coreWith252 → 253755391 ≤ p := by
  obtain ⟨h252, h253⟩ := required_pair_of_balance hP E hm4 he4 hC h779 hFar
  refine ⟨h252, h253, ?_⟩
  intro p hp hout
  have hp779 : p ∉ coreWith779 := fun h => hout (Finset.mem_insert_of_mem h)
  have hpCore : p ∉ coreWith103 := fun h => hp779 (Finset.mem_insert_of_mem h)
  have hpNe779 : p ≠ 77948683 := fun h => hp779 (Finset.mem_insert.mpr (Or.inl h))
  have hpNe252 : p ≠ 252706303 := fun h => hout (Finset.mem_insert.mpr (Or.inl h))
  have hpLo := lt_of_le_of_ne (hFar p hp hpCore hpNe779) hpNe252.symm
  by_contra! hpHi
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    by_contra hcOut
    have hcP := (facts hP (supported_eleven (e := e)) E).1 c hc hc2
      (by simpa using hc11) p hp hcd
    have hcSmall := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hcd
    have hcEq : c = 77948683 := by
      by_contra hn
      have := hFar c hcP hcOut hn
      omega
    subst c
    have hComposite : ¬ Nat.Prime (2 * 77948683 - 1) :=
      Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 155897365) (by decide) (by decide)
    exact not_dvd_succ_of_four_mul (hP p hp).1 (hP p hp).2 hc hc2 (by omega) hComposite hcd
  have hmem := supported_interval_cases hP E hm4 he4 hC hp hpCore hFactors (by omega) (by omega)
  have hChecked : ∀ q ∈ insert 46137211 OMA.Erdos1052Z11SieveAfter10307263.candidates,
      252706303 < q → 253755391 ≤ q := by decide
  exact (not_le_of_gt hpHi) (hChecked p hmem hpLo)

/-- Refine the second prime to three possibilities and identify the successor of 252706303. -/
theorem second_cases_and_third_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (hLeast : ∀ p ∈ P, p ∉ coreWith103 → 77948683 ≤ p) :
    ∃ p ∈ candidates, p ∈ P ∧ p ∉ coreWith779 ∧
      (∀ q ∈ P, q ∉ coreWith779 → p ≤ q) ∧
      (p = 252706303 → 253755391 ∈ P ∧ ∀ q ∈ P, q ∉ coreWith252 → 253755391 ≤ q) := by
  obtain ⟨p, hpc, hp, hpo, hmin⟩ := second_cases_of_balance hP E hm4 he4 hC h779 hLeast
  by_cases hLarge : 252706303 ≤ p
  · have hFar (q : ℕ) (hq : q ∈ P) (hqo : q ∉ coreWith103) (hne : q ≠ 77948683) :
        252706303 ≤ q :=
      hLarge.trans (hmin q hq (fun h => (Finset.mem_insert.mp h).elim hne hqo))
    obtain ⟨h252, h253, hthird⟩ := large_second_of_balance hP E hm4 he4 hC h779 hFar
    have heq : p = 252706303 := le_antisymm (hmin 252706303 h252 (by decide)) hLarge
    subst p
    exact ⟨252706303, by decide, h252, hpo, hmin, fun _ => ⟨h253, hthird⟩⟩
  · have hChecked : ∀ q ∈ OMA.Erdos1052Z11SecondAfter77948683.candidates,
        q < 252706303 → q ∈ candidates := by decide
    exact ⟨p, hChecked p hpc (lt_of_not_ge hLarge), hp, hpo, hmin, fun h => by omega⟩

/-- The refined second and conditional third values hold directly for the integer. -/
theorem second_divisor_cases_and_third {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n)
    (hLeast : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWith103 → 77948683 ≤ q) :
    ∃ p ∈ candidates, p.Prime ∧ p ∣ n ∧ p ∉ coreWith779 ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith779 → p ≤ q) ∧
      (p = 252706303 → 253755391 ∣ n ∧
        ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith252 → 253755391 ≤ q) := by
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
  have hmin (q : ℕ) (hq : q ∈ P) (hqo : q ∉ coreWith103) : 77948683 ≤ q := by
    have hq11 : q ≠ 11 := by simpa using (Finset.mem_filter.mp hq).2
    exact hLeast q (hP q hq).1 (hP q hq).2 hq11 (hpd hq) hqo
  obtain ⟨p, hpc, hp, hpo, hnext, hthird⟩ := second_cases_and_third_of_balance hP E hm4 he4 hC
    (hmem prime77948683 (by decide) (by decide) h779) hmin
  refine ⟨p, hpc, (hP p hp).1, hpd hp, hpo, ?_, ?_⟩
  · intro q hq hq2 hq11 hqd hqo
    exact hnext q (hmem hq hq2 hq11 hqd) hqo
  · intro heq
    obtain ⟨h253, h253min⟩ := hthird heq
    refine ⟨hpd h253, ?_⟩
    intro q hq hq2 hq11 hqd hqo
    exact h253min q (hmem hq hq2 hq11 hqd) hqo

end OMA.Erdos1052Z11ThreeSecondCasesAfter77948683
