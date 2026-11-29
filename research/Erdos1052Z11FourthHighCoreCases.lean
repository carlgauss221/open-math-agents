import Erdos1052Z11FourthExteriorAfterCore45
import Erdos1052Z11FourthCoreMultiplier
import Erdos1052Z11FourthHighCoreSieve
import Erdos1052Z11FourthHighCorePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourthHighCoreCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11FourthExteriorAfterCore45 (far_fourth_prime_cases)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11FourthExteriorCaps (fourthBands)
open OMA.Erdos1052Z11FourthCoreMultiplier (shape_in_high_multipliers)
open OMA.Erdos1052Z11FourthHighCoreSieve (highCoreCandidates high_candidate_counts high_candidate_cases)
open OMA.Erdos1052Z11FourthHighCorePrimes (highCorePrimes prime_of_mem_highCorePrimes)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 17000
set_option maxHeartbeats 6500000

theorem high_candidate_counts_and_primality :
    (highCoreCandidates 57541523965341613).card = 31 ∧
      (highCoreCandidates 57541523968855453).card = 28 ∧
      ∀ b ∈ partners, ∀ s ∈ highCoreCandidates b, s.Prime := by
  refine ⟨high_candidate_counts.1, high_candidate_counts.2, ?_⟩
  have hSub : ∀ b ∈ partners, highCoreCandidates b ⊆ highCorePrimes := by decide +kernel
  intro b hb s hs
  exact prime_of_mem_highCorePrimes (hSub b hb hs)

/-- In the higher window, the fourth prime lies in the checked core-supported
list whenever its successor has no factor among the three earlier exterior primes. -/
theorem far_fourth_high_core_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun t => ¬ t ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧
      p < q ∧ q < r ∧ r < s ∧ s < 200000000000000000000000 ∧
      (∀ t ∈ P \ C, p ≤ t) ∧ (∀ t ∈ P \ insert p C, q ≤ t) ∧
      (∀ t ∈ P \ insert q (insert p C), r ≤ t) ∧
      (∀ t ∈ P \ insert r (insert q (insert p C)), s ≤ t) ∧
      (6700000000000000000000 ≤ s →
        q < 100000000000000000000 ∧ r < 200000000000000000000 ∧
        ((∀ t ∈ ({p, q, r} : Finset ℕ), ¬ t ∣ s + 1) → s ∈ highCoreCandidates b)) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun t => ¬ t ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, hrs, _, hsHi,
    hFirst, hSecond, hThird, hFourth, _, hFactors, hCutoffs, _⟩ :=
    far_fourth_prime_cases h hS hm4 he4 hb hCore hAbsent
  refine ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, hrs, hsHi,
    hFirst, hSecond, hThird, hFourth, ?_⟩
  intro hsLo
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  have hqList : q ∈ secondCandidates b :=
    (Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1).2
  obtain ⟨hqFloor, _⟩ := second_data hb hqList hqHi
  have hqSmall : q < 100000000000000000000 := by
    by_contra! hqBig
    have hsSmall := hCutoffs 100000000000000000000 100000000000000000000
      6000000000000000000000 (by decide +kernel) hqBig (hqBig.trans hqr.le)
    omega
  have hrSmall : r < 200000000000000000000 := by
    by_contra! hrBig
    have hsSmall := hCutoffs 62331255119565671263 200000000000000000000
      6700000000000000000000 (by decide +kernel) hqFloor hrBig
    omega
  refine ⟨hqSmall, hrSmall, ?_⟩
  intro hNoSource
  have hFactorsC : ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ s + 1 → t ∈ C := by
    intro t htPrime ht2 ht11 htD
    have ht := hFactors t htPrime ht2 ht11 htD
    simp only [Finset.mem_insert] at ht
    rcases ht with hEq | hEq | hEq | htC
    · exact (hNoSource t (by simp [hEq]) htD).elim
    · exact (hNoSource t (by simp [hEq]) htD).elim
    · exact (hNoSource t (by simp [hEq]) htD).elim
    · exact htC
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  have hsC : s ∉ C := fun h =>
    hsOut (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  obtain ⟨a, j, d, ha, hd, hEq⟩ :=
    shape_in_high_multipliers hP E hm4 he4 hb hCoreP hsP hsC hFactorsC hsHi
  exact high_candidate_cases hb (hP s hsP).1 ha hd hEq hsLo hsHi

end OMA.Erdos1052Z11FourthHighCoreCases
