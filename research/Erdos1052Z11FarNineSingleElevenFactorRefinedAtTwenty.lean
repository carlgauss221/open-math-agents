import Erdos1052Z11FarNineElevenRemainingWindow
import Erdos1052Z11Core45SeedDivisorSmallSuccessor
import Erdos1052Z11NearSingleElevenRefinedAtTwenty
import Erdos1052Z11NineTenLargeElevenCapsAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNineSingleElevenFactorRefinedAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor (core45_seed_divisor_successor_no_small_prime)
open OMA.Erdos1052Z11FarNineElevenRemainingWindow
  (core45_far_nine_eleven_seed_large_support core45_far_nine_eleven_half_avoids_small_divisor_rows)
open OMA.Erdos1052Z11NearSingleElevenRefinedAtTwenty (nearSingleElevenRefinedCandidates
  near_single_eleven_refined_candidates_card core45_near_nine_single_eleven_factor_refined_at_twenty)
open OMA.Erdos1052Z11NearElevenWideRemainingWindow (core45_nine_eleven_half_in_wide_prime_window)
open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (mem_near_eleven_wide_prime_range)
open OMA.Erdos1052Z11NearPrimeElevenPeriodicRows
  (nearPrimeElevenPeriodicRows prime_eleven_successor_of_periodic_row)
open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck (mem_nearPrimeElevenIndexRange)
open OMA.Erdos1052Z11NearNineSingleElevenFactorAtTwenty (nearPrimeElevenHalfCandidates)
open OMA.Erdos1052Z11NearSingleElevenOverlapMembership (data_of_single_eleven_direct_overlap)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants (nineTenLargeElevenCap)
open private candidates_eq_range from Erdos1052Z11NearSingleElevenOriginalFacts

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- The far profile with a single large eleven-seed factor satisfies the
periodic sieve, the direct-divisor sieve, and the far exponent bound. -/
theorem core45_far_nine_single_eleven_factor_refined_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let t := e / 2
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → Y.Prime ∧ Y ∈ G ∧
      t ∈ nearSingleElevenRefinedCandidates.filter (fun i => i ≤ 121237) := by
  intro P T G e t Y E hCount hNine hOne
  have hProduct : (∏ p ∈ E, p) = Y :=
    core45_far_nine_eleven_seed_large_support h hS hm4 he4 hb hCore hAbsent hCount hNine
  obtain ⟨p,hE⟩ := Finset.card_eq_one.mp hOne
  have hpE : p ∈ E := by rw [hE]; exact Finset.mem_singleton_self p
  have hpG : p ∈ G := Finset.mem_of_mem_filter _ hpE
  have hpT : p ∈ T := Finset.mem_of_mem_filter _ hpG
  have hpPrime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1))
  rw [hE,Finset.prod_singleton] at hProduct
  have hYPrime : Y.Prime := hProduct ▸ hpPrime
  have hYG : Y ∈ G := hProduct ▸ hpG
  obtain ⟨_,_,_,_,hFarCap⟩ :=
    core45_nine_ten_large_eleven_caps_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  have heHi : e ≤ nineTenLargeElevenCap false G.card E.card := hFarCap hAbsent
  rw [hNine,hOne] at heHi
  change e ≤ 242474 at heHi
  have htHi : t ≤ 121237 := by dsimp only [t]; omega
  have htWide := core45_nine_eleven_half_in_wide_prime_window h hS hm4 he4 hb hCore hCount hNine
  obtain ⟨htLo,_,htPrime⟩ := (mem_near_eleven_wide_prime_range (by omega : t ≤ 245817)).mp htWide
  have htOdd : Odd t := htPrime.odd_of_ne_two (by omega)
  have he : 2 * t = e := by change e % 4 = 2 at he4; dsimp only [t]; omega
  have hRows (q d a : ℕ) (hRow : (q,d,a) ∈ nearPrimeElevenPeriodicRows) : t % d ≠ a := by
    intro hResidue
    obtain ⟨r,hrPrime,hrTwo,hrEleven,hrSmall,hrDiv⟩ :=
      prime_eleven_successor_of_periodic_row hRow htOdd hResidue
    rw [he] at hrDiv
    exact core45_seed_divisor_successor_no_small_prime h hS hm4 he4 hb hCore hYPrime
      (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)) hrPrime hrTwo hrEleven hrSmall hrDiv
  have hOriginal : t ∈ nearPrimeElevenHalfCandidates := by
    rw [candidates_eq_range]
    exact (mem_nearPrimeElevenIndexRange (by omega : t ≤ 124933)).mpr ⟨htLo,by omega,htPrime,hRows⟩
  have hNo := core45_far_nine_eleven_half_avoids_small_divisor_rows h hS hm4 he4 hb hCore
    hAbsent hCount hNine
  refine ⟨hYPrime,hYG,Finset.mem_filter.mpr ⟨?_,htHi⟩⟩
  refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hOriginal,?_⟩
  intro hOverlap
  exact hNo (data_of_single_eleven_direct_overlap (List.mem_toFinset.mp hOverlap)).2

/-- The common 2,626-element set covers both profiles with one eleven-seed factor. -/
theorem core45_nine_single_eleven_half_in_refined_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 20 → G.card = 9 → E.card = 1 →
      n.factorization 11 / 2 ∈ nearSingleElevenRefinedCandidates := by
  intro P T G E hCount hNine hOne
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c,hc,hcD⟩ := hClose
    exact core45_near_nine_single_eleven_factor_refined_at_twenty h hS hm4 he4 hb hCore hc hcD
      hCount hNine hOne
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c,hc,hcD⟩
    have hFar := core45_far_nine_single_eleven_factor_refined_at_twenty h hS hm4 he4 hb hCore
      hAbsent hCount hNine hOne
    exact (Finset.mem_filter.mp hFar.2.2).1

#print axioms core45_far_nine_single_eleven_factor_refined_at_twenty
#print axioms core45_nine_single_eleven_half_in_refined_window
#print axioms near_single_eleven_refined_candidates_card

end OMA.Erdos1052Z11FarNineSingleElevenFactorRefinedAtTwenty
