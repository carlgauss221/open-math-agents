import Erdos1052Z11LeastExteriorAfterCore45And46
import Erdos1052Z11Core45FarSieveData
import Erdos1052Z11Core45FarSieveTable
import Erdos1052Z11Core45FarCandidatePrimes
import Erdos1052Z11DivisorsAfter2179742219647188991
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LeastPrimeCandidatesAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance incompatible_of_balance)
open OMA.Erdos1052Z11LeastExteriorAfterCore45And46 (least_exterior_core45_of_balance)
open OMA.Erdos1052Z11Core45FarSieveData (shape_in_multipliers)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates shape_cases)
open OMA.Erdos1052Z11Core45FarCandidatePrimes (farSurvivorPrimes prime_of_mem_farSurvivorPrimes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private prime25364273089539473407 prime40509232342592651263 from Erdos1052Z11DivisorsAfter2179742219647188991

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

/-- The complete supported candidate set, including the two previously checked close primes. -/
def leastPrimeCandidates (b : ℕ) : Finset ℕ := closePrimes ∪ farCandidates b

private theorem prime_of_mem_closePrimes {p : ℕ} (hp : p ∈ closePrimes) : p.Prime := by
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact prime25364273089539473407
  · exact prime40509232342592651263

theorem candidate_counts_and_primality :
    (leastPrimeCandidates 57541523965341613).card = 37 ∧
    (leastPrimeCandidates 57541523968855453).card = 34 ∧
    (farCandidates 57541523965341613).card = 35 ∧ (farCandidates 57541523968855453).card = 32 ∧
    ∀ b ∈ partners, ∀ p ∈ leastPrimeCandidates b, p.Prime := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have hFar : ∀ b ∈ partners, farCandidates b ⊆ farSurvivorPrimes := by decide +kernel
  intro b hb p hp
  rcases Finset.mem_union.mp hp with hNear | hFarMem
  · exact prime_of_mem_closePrimes hNear
  · exact prime_of_mem_farSurvivorPrimes (hFar b hb hFarMem)

/-- Both 45-prime cores have a least exterior prime in their finite lists.
If either close candidate occurs, it is the least exterior prime. -/
theorem least_prime_cases_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) :
    let C := coreWith2179742219647188991 b
    ∃ p ∈ P \ C, p ∈ leastPrimeCandidates b ∧ (∀ q ∈ P \ C, p ≤ q) ∧
      ∀ c ∈ closePrimes, c ∈ P → p = c := by
  obtain ⟨p, hp, _, hHi, hMin, hFactors⟩ := least_exterior_core45_of_balance hP E hm4 he4 hb hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  have hNear := (floor_and_cases_of_balance hP E hm4 he4 hb hCore p hpP hpOut).2
  refine ⟨p, hp, ?_, hMin, ?_⟩
  · apply Finset.mem_union.mpr
    by_cases hSmall : p ≤ 40937834332561810274
    · exact Or.inl (hNear hSmall)
    · obtain ⟨a, j, d, ha, hd, hShape⟩ := shape_in_multipliers hP E hm4 he4 hb hCore hpP hpOut hFactors hHi
      exact Or.inr (shape_cases hb (hP p hpP).1 ha hd hShape (Nat.succ_le_of_lt (lt_of_not_ge hSmall)) hHi)
  · intro c hc hcP
    have hData : ∀ b ∈ partners, ∀ c ∈ closePrimes,
        c ∉ coreWith2179742219647188991 b ∧ c ≤ 40937834332561810274 := by decide +kernel
    obtain ⟨hcOut, hcHi⟩ := hData b hb c hc
    have hpNear := hNear ((hMin c (Finset.mem_sdiff.mpr ⟨hcP, hcOut⟩)).trans hcHi)
    by_contra hNe
    have hPair : ∀ p ∈ closePrimes, ∀ c ∈ closePrimes, p ≠ c →
        (p = 25364273089539473407 ∧ c = 40509232342592651263) ∨
        (p = 40509232342592651263 ∧ c = 25364273089539473407) := by decide +kernel
    rcases hPair p hpNear c hc hNe with ⟨hpEq, hcEq⟩ | ⟨hpEq, hcEq⟩
    · exact incompatible_of_balance hP E hb hCore (hpEq ▸ hpP) (hcEq ▸ hcP)
    · exact incompatible_of_balance hP E hb hCore (hcEq ▸ hcP) (hpEq ▸ hpP)

/-- The finite lists and the close-candidate characterization hold on n. -/
theorem least_prime_cases {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, p ∈ leastPrimeCandidates b ∧ (∀ q ∈ P \ C, p ≤ q) ∧
      ∀ c ∈ closePrimes, c ∣ n → p = c := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hOdd : ∀ b ∈ partners, 2 ∉ coreWith2179742219647188991 b ∧ 11 ∉ coreWith2179742219647188991 b := by decide +kernel
  obtain ⟨hTwo, hEleven⟩ := hOdd b hb
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hMem {q : ℕ} (h2 : q ≠ 2) (h11 : q ≠ 11) (hq : q ∈ n.primeFactors) : q ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, hq⟩, by simpa using h11⟩
  have hCoreP : coreWith2179742219647188991 b ⊆ P :=
    fun q hq => hMem (fun h => hTwo (h ▸ hq)) (fun h => hEleven (h ▸ hq)) (hCore hq)
  obtain ⟨p, hp, hList, hLeast, hClose⟩ := least_prime_cases_of_balance hP E hm4 he4 hb hCoreP
  refine ⟨p, hp, hList, hLeast, ?_⟩
  intro c hc hcD
  have hOddC : ∀ c ∈ closePrimes, c ≠ 2 ∧ c ≠ 11 := by decide
  obtain ⟨hc2, hc11⟩ := hOddC c hc
  exact hClose c hc (hMem hc2 hc11 (Nat.mem_primeFactors.mpr ⟨prime_of_mem_closePrimes hc, hcD, hn⟩))

end OMA.Erdos1052Z11LeastPrimeCandidatesAfterCore45
