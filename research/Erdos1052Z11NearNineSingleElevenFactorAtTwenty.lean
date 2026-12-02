import Erdos1052Z11NearNoSmallPrimeSeeds
import Erdos1052Z11NearNinePrimeElevenPeriodicCases
import Erdos1052Z11NearPrimeElevenPeriodicIndexCheck
import Erdos1052Z11NearPrimeElevenPeriodicCountLow
import Erdos1052Z11NearPrimeElevenPeriodicCountMiddle
import Erdos1052Z11NearPrimeElevenPeriodicCountHigh

namespace OMA.Erdos1052Z11NearNineSingleElevenFactorAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearNoSmallPrimeSeeds (core45_near_no_small_prime_seed_at_twenty)
open OMA.Erdos1052Z11NearNinePrimeElevenPeriodicCases
  (core45_near_nine_large_prime_eleven_seed_periodic_cases)
open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck
  (nearPrimeElevenIndexRange mem_nearPrimeElevenIndexRange)
open OMA.Erdos1052Z11NearPrimeElevenPeriodicCount
  (near_prime_eleven_periodic_count_low near_prime_eleven_periodic_count_middle
    near_prime_eleven_periodic_count_high)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

/-- The prime half-indices allowed by the successor congruences for a single large factor. -/
def nearPrimeElevenHalfCandidates : List ℕ :=
  nearPrimeElevenIndexRange 191 42000 ++
    (nearPrimeElevenIndexRange 42191 42000 ++ nearPrimeElevenIndexRange 84191 40743)

private theorem length_of_three_ranges {A B C : List ℕ} {a b c : ℕ}
    (hA : A.length = a) (hB : B.length = b) (hC : C.length = c) :
    (A ++ (B ++ C)).length = a + (b + c) := by
  simp only [List.length_append, hA, hB, hC]

theorem near_prime_eleven_half_candidates_length : nearPrimeElevenHalfCandidates.length = 4447 :=
  length_of_three_ranges near_prime_eleven_periodic_count_low
    near_prime_eleven_periodic_count_middle near_prime_eleven_periodic_count_high

/-- If the normalized eleven seed has a single large factor in the close nine-large
profile, its half-index belongs to the certified list. -/
theorem core45_near_nine_single_eleven_factor_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let t := e / 2
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 9 → E.card = 1 →
      Y.Prime ∧ Y ∈ G ∧ t ∈ nearPrimeElevenHalfCandidates := by
  intro P T G e t Y E hCount hNine hOne
  have hProduct : (∏ p ∈ E, p) = Y :=
    (core45_near_no_small_prime_seed_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hNine).2.2
  obtain ⟨p,hE⟩ := Finset.card_eq_one.mp hOne
  have hpE : p ∈ E := by rw [hE]; exact Finset.mem_singleton_self p
  have hpG : p ∈ G := Finset.mem_of_mem_filter _ hpE
  have hpT : p ∈ T := Finset.mem_of_mem_filter _ hpG
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1))
  rw [hE, Finset.prod_singleton] at hProduct
  have hYPrime : Y.Prime := hProduct ▸ hpPrime
  obtain ⟨⟨hY,hPrime,hLo,hHi⟩,hRows⟩ :=
    core45_near_nine_large_prime_eleven_seed_periodic_cases h hS hm4 he4 hb hCore hc hcD
      hCount hNine hYPrime
  refine ⟨hYPrime,hY,?_⟩
  simp only [nearPrimeElevenHalfCandidates, List.mem_append]
  by_cases hLow : t < 42191
  · exact Or.inl ((mem_nearPrimeElevenIndexRange hHi).mpr ⟨hLo,by omega,hPrime,hRows⟩)
  · by_cases hMid : t < 84191
    · exact Or.inr (Or.inl ((mem_nearPrimeElevenIndexRange hHi).mpr
        ⟨by omega,by omega,hPrime,hRows⟩))
    · exact Or.inr (Or.inr ((mem_nearPrimeElevenIndexRange hHi).mpr
        ⟨by omega,by omega,hPrime,hRows⟩))

#print axioms near_prime_eleven_half_candidates_length
#print axioms core45_near_nine_single_eleven_factor_at_twenty

end OMA.Erdos1052Z11NearNineSingleElevenFactorAtTwenty
