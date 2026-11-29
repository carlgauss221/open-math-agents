import Erdos1052Z11FourMinimaAfter10307263
import Erdos1052Z11Exclude252706303Minimum
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThreeMinimaAfter10307263

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11SieveAfter10307263 (source1933_cases_above_87093247_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private core_primes from Erdos1052Z11LeastAfter10307263

set_option maxRecDepth 16384

def candidates : Finset ℕ := {77948683, 87093247, 119002003}

/-- The abundance contradiction eliminates 252706303 as a least additional prime. -/
theorem least_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : coreWith103 ⊆ P) (hNo461 : 46137211 ∉ P) :
    ∃ p ∈ candidates, p ∈ P ∧ p ∉ coreWith103 ∧ ∀ q ∈ P, q ∉ coreWith103 → p ≤ q := by
  obtain ⟨p, hpc, hp, hpout, hmin⟩ :=
    OMA.Erdos1052Z11FourMinimaAfter10307263.least_cases_of_balance hP E hm4 he4 hC hNo461
  have hNot : p ≠ 252706303 := by
    intro heq
    subst p
    apply OMA.Erdos1052Z11Exclude252706303Minimum.impossible_of_252706303_minimum
      hP E hm4 he4 hC hp hmin
    intro q hq hd
    exact source1933_cases_above_87093247_of_balance hP E hm4 he4 hC
      (fun r hr hout => (by decide : 87093248 ≤ 252706303).trans (hmin r hr hout)) hq hd
  have hSet : OMA.Erdos1052Z11FourMinimaAfter10307263.candidates.erase 252706303 =
      candidates := by decide
  refine ⟨p, ?_, hp, hpout, hmin⟩
  rw [← hSet]
  exact Finset.mem_erase.mpr ⟨hNot, hpc⟩

/-- The least additional simple divisor of the integer belongs to the three remaining cases. -/
theorem least_divisor_cases {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ p ∈ coreWith103, p ∣ n) (hNo461 : ¬ 46137211 ∣ n) :
    ∃ p ∈ candidates, p.Prime ∧ p ∣ n ∧ p ∉ coreWith103 ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith103 → p ≤ q := by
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
  obtain ⟨p, hpc, hp, hpout, hmin⟩ := least_cases_of_balance hP E hm4 he4 hC
    (fun hp => hNo461 (hpd hp))
  refine ⟨p, hpc, (hP p hp).1, hpd hp, hpout, ?_⟩
  intro q hq hq2 hq11 hqd hqo
  exact hmin q (hmem hq hq2 hq11 hqd) hqo

end OMA.Erdos1052Z11ThreeMinimaAfter10307263
