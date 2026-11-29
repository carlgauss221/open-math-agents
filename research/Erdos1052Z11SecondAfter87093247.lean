import Erdos1052Z11Required119002003After87093247
import Erdos1052Z11LeastAfter10307263
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SecondAfter87093247

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11Required119002003After87093247 (required_119002003_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private supported_interval_cases from Erdos1052Z11SieveAfter10307263
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime87093247 from Erdos1052Z11SourcesAt46137211

set_option maxRecDepth 16384

def coreWith870 : Finset ℕ := insert 87093247 coreWith103

/-- With 87093247 least outside the core, 119002003 is next. -/
theorem second_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h870 : 87093247 ∈ P) (hLeast : ∀ p ∈ P, p ∉ coreWith103 → 87093247 ≤ p) :
    119002003 ∈ P ∧ ∀ p ∈ P, p ∉ coreWith870 → 119002003 ≤ p := by
  refine ⟨required_119002003_of_balance hP E hm4 he4 hC h870 hLeast, ?_⟩
  intro p hp hout
  have hpCore : p ∉ coreWith103 := fun h => hout (Finset.mem_insert_of_mem h)
  have hpLow := hLeast p hp hpCore
  by_contra! hpUpper
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    have hcP := (facts hP (supported_eleven (e := e)) E).1 c hc hc2
      (by simpa using hc11) p hp hcd
    have hcSmall := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hcd
    by_contra hcCore
    have := hLeast c hcP hcCore
    omega
  have hmem := supported_interval_cases hP E hm4 he4 hC hp hpCore hFactors
    (by omega) (by omega)
  have hSmall : ∀ q ∈ insert 46137211 OMA.Erdos1052Z11SieveAfter10307263.candidates,
      87093247 ≤ q → q < 119002003 → q = 87093247 := by decide
  exact hout (Finset.mem_insert.mpr (Or.inl (hSmall p hmem hpLow hpUpper)))

/-- The next least simple divisor of the integer after 87093247 is 119002003. -/
theorem second_divisor {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h870 : 87093247 ∣ n)
    (hLeast : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWith103 → 87093247 ≤ q) :
    119002003 ∣ n ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith870 → 119002003 ≤ q := by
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
  obtain ⟨hp, hnext⟩ := second_of_balance hP E hm4 he4 hC
    (hmem prime87093247 (by decide) (by decide) h870) hlo
  refine ⟨hpd hp, ?_⟩
  intro q hq hq2 hq11 hqd hqo
  exact hnext q (hmem hq hq2 hq11 hqd) hqo

end OMA.Erdos1052Z11SecondAfter87093247
