import Erdos1052Z11LeastExteriorAfterCore45And46
import Erdos1052Z11Core46SieveData
import Erdos1052Z11Core46SieveTable
import Erdos1052Z11Core46CandidatePrimes

namespace OMA.Erdos1052Z11LeastPrimeCandidatesAfterCore46

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes candidateCutoffs)
open OMA.Erdos1052Z11ExteriorCore46Certificates (core46 outerLimit)
open OMA.Erdos1052Z11LeastExteriorAfterCore45And46 (least_exterior_of_balance)
open OMA.Erdos1052Z11Core46SieveData (lowerCutoff_eq shape_in_multipliers)
open OMA.Erdos1052Z11Core46SieveTable (leastPrimeCandidates shape_cases)
open OMA.Erdos1052Z11Core46CandidatePrimes (survivorPrimes prime_of_mem_survivorPrimes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

/-- All four lists consist of primes. Their sizes distinguish the two first-partner cases. -/
theorem candidate_counts_and_primality :
    (leastPrimeCandidates 57541523965341613 25364273089539473407).card = 40 ∧
    (leastPrimeCandidates 57541523965341613 40509232342592651263).card = 39 ∧
    (leastPrimeCandidates 57541523968855453 25364273089539473407).card = 36 ∧
    (leastPrimeCandidates 57541523968855453 40509232342592651263).card = 36 ∧
    ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ p ∈ leastPrimeCandidates b c, p.Prime := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have hSub : ∀ b ∈ partners, ∀ c ∈ closePrimes, leastPrimeCandidates b c ⊆ survivorPrimes := by
    decide +kernel
  exact fun b hb c hc p hp => prime_of_mem_survivorPrimes (hSub b hb c hc hp)

/-- The least exterior prime is in the certified list for its profile. -/
theorem least_prime_cases_of_balance {m e b c N : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCore : core46 b c ⊆ P) (hCut : (c, N) ∈ candidateCutoffs b) :
    ∃ p ∈ P \ core46 b c, p ∈ leastPrimeCandidates b c ∧ ∀ q ∈ P \ core46 b c, p ≤ q := by
  obtain ⟨p, hp, hLo, hHi, hMin, hFactors⟩ := least_exterior_of_balance hP E hm4 he4 hb hc hCore hCut
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨a, j, d, ha, hd, hShape⟩ := shape_in_multipliers hP E hm4 he4 hb hc hCore hpP hpOut hFactors hHi
  rw [← lowerCutoff_eq hb hCut] at hLo
  exact ⟨p, hp, shape_cases hb hc (hP p hpP).1 ha hd hShape hLo hHi, hMin⟩

/-- The four finite candidate sets apply directly to the simple divisors of n. -/
theorem least_prime_cases {n b c N : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCut : (c, N) ∈ candidateCutoffs b)
    (hCore : core46 b c ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ core46 b c, p ∈ leastPrimeCandidates b c ∧ ∀ q ∈ P \ core46 b c, p ≤ q := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hCandidate : ∀ b ∈ partners, ∀ t ∈ candidateCutoffs b, t.1 ∈ closePrimes := by decide +kernel
  have hc := hCandidate b hb (c, N) hCut
  have hOdd : ∀ b ∈ partners, ∀ c ∈ closePrimes, 2 ∉ core46 b c ∧ 11 ∉ core46 b c := by decide +kernel
  obtain ⟨hTwo, hEleven⟩ := hOdd b hb c hc
  exact least_prime_cases_of_balance hP E hm4 he4 hb hc (fun q hq =>
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(fun eq => hTwo (eq ▸ hq)), hCore hq⟩,
      by simpa using (show q ≠ 11 from fun eq => hEleven (eq ▸ hq))⟩) hCut

end OMA.Erdos1052Z11LeastPrimeCandidatesAfterCore46
