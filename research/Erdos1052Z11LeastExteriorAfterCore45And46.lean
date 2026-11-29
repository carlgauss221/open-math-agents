import Erdos1052Z11ExteriorAbundance
import Erdos1052Z11ExteriorCore46Certificates
import Erdos1052Z11ExteriorCore45Certificates
import Erdos1052Z11DivisorsAfter2179742219647188991

namespace OMA.Erdos1052Z11LeastExteriorAfterCore45And46

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes candidateCutoffs coreWith2179742219647188991 floor_and_cases_of_balance
    further_ge_after_candidate_of_balance)
open OMA.Erdos1052Z11ExteriorCore46Certificates
  (core46 outerLimit seed_exponents_ge outerLimit_ge_three tailDelta_lt_one abundance_cap)
open OMA.Erdos1052Z11ExteriorAbundance (least_exterior_lt)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- Both 46-prime profiles have a least exterior divisor in an explicit finite interval.
Every odd prime factor of its successor away from 11 is in the core. -/
theorem least_exterior_of_balance {m e b c N : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCore : core46 b c ⊆ P) (hCut : (c, N) ∈ candidateCutoffs b) :
    ∃ p ∈ P \ core46 b c, N ≤ p ∧ p < outerLimit c ∧
      (∀ q ∈ P \ core46 b c, p ≤ q) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ core46 b c) := by
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hc hCore
  obtain ⟨p, hp, hpUpper, hLeast, hFactors⟩ := least_exterior_lt hP E hCore hm he (outerLimit_ge_three c)
    (tailDelta_lt_one c) (abundance_cap b hb c hc)
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  have hcP := hCore (Finset.mem_insert_self c (coreWith2179742219647188991 b))
  have hCore45 := Finset.Subset.trans (Finset.subset_insert c (coreWith2179742219647188991 b)) hCore
  exact ⟨p, hp, further_ge_after_candidate_of_balance hP E hb hCore45 hCut hcP hpP hpOut,
    hpUpper, hLeast, hFactors⟩

/-- The 45-prime profiles also have a least exterior prime below a common finite cutoff. -/
theorem least_exterior_core45_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) :
    let C := coreWith2179742219647188991 b
    ∃ p ∈ P \ C, 25364273089539473407 ≤ p ∧ p < 4240000000000000000000 ∧
      (∀ q ∈ P \ C, p ≤ q) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ C) := by
  obtain ⟨hm, he⟩ := OMA.Erdos1052Z11ExteriorCore45Certificates.seed_exponents_ge hP E hm4 he4 hb hCore
  obtain ⟨p, hp, hUpper, hLeast, hFactors⟩ := least_exterior_lt hP E hCore hm he
    (by decide) OMA.Erdos1052Z11ExteriorCore45Certificates.tailDelta_lt_one
    (OMA.Erdos1052Z11ExteriorCore45Certificates.abundance_cap b hb)
  obtain ⟨hpP, hOut⟩ := Finset.mem_sdiff.mp hp
  have hLower := (floor_and_cases_of_balance hP E hm4 he4 hb hCore p hpP hOut).1
  exact ⟨p, hp, hLower, hUpper, hLeast, hFactors⟩

/-- The bounded least-prime statement under the original unitary-perfect hypotheses. -/
theorem least_exterior {n b c N : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCut : (c, N) ∈ candidateCutoffs b)
    (hCore : core46 b c ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ core46 b c, N ≤ p ∧ p < outerLimit c ∧
      (∀ q ∈ P \ core46 b c, p ≤ q) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ core46 b c) := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hCandidate : ∀ b ∈ partners, ∀ t ∈ candidateCutoffs b, t.1 ∈ closePrimes := by decide +kernel
  have hc := hCandidate b hb (c, N) hCut
  have hOdd : ∀ b ∈ partners, ∀ c ∈ closePrimes, 2 ∉ core46 b c ∧ 11 ∉ core46 b c := by decide +kernel
  obtain ⟨h2, h11⟩ := hOdd b hb c hc
  exact least_exterior_of_balance hP E hm4 he4 hb hc (fun q hq =>
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(fun eq => h2 (eq ▸ hq)), hCore hq⟩,
      by simpa using (show q ≠ 11 from fun eq => h11 (eq ▸ hq))⟩) hCut

end OMA.Erdos1052Z11LeastExteriorAfterCore45And46
