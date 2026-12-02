import Erdos1052Z11FarNineSingleElevenFactorRefinedAtTwenty
import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11NineSingleElevenExtraPeriodicSound

namespace OMA.Erdos1052Z11NineSingleElevenExtendedAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11FarNineSingleElevenFactorRefinedAtTwenty
  (core45_nine_single_eleven_half_in_refined_window core45_far_nine_single_eleven_factor_refined_at_twenty)
open OMA.Erdos1052Z11NearSingleElevenRefinedAtTwenty (nearSingleElevenRefinedCandidates)
open OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor (core45_seed_divisor_successor_no_small_prime)
open OMA.Erdos1052Z11NineSingleElevenExtraPeriodicRows
  (elevenExtraIndexPass eleven_extra_index_pass eleven_extra_successor_of_periodic_row)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- The common candidates after the additional successor tests. -/
def extendedSingleElevenCandidates : Finset ℕ :=
  nearSingleElevenRefinedCandidates.filter (fun t => elevenExtraIndexPass t = true)

/-- The additional exponent bound for the far profile. -/
def farExtendedSingleElevenCandidates : Finset ℕ :=
  extendedSingleElevenCandidates.filter (fun t => t ≤ 121237)

/-- A single large eleven factor forces the extended common half-index sieve. -/
theorem core45_nine_single_eleven_half_in_extended_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let t := e / 2
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → t ∈ extendedSingleElevenCandidates := by
  intro P T G e t Y E hCount hNine hOne
  have hOld : t ∈ nearSingleElevenRefinedCandidates :=
    core45_nine_single_eleven_half_in_refined_window h hS hm4 he4 hb hCore hCount hNine hOne
  have hProduct : (∏ p ∈ E, p) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  obtain ⟨p,hE⟩ := Finset.card_eq_one.mp hOne
  have hpE : p ∈ E := by rw [hE]; exact Finset.mem_singleton_self p
  have hpT : p ∈ T := Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hpE)
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1))
  rw [hE,Finset.prod_singleton] at hProduct
  have hYPrime : Y.Prime := hProduct ▸ hpPrime
  have he : 2 * t = e := by change e % 4 = 2 at he4; dsimp only [t]; omega
  apply Finset.mem_filter.mpr
  refine ⟨hOld, eleven_extra_index_pass ?_⟩
  intro q d a hRow hMod
  obtain ⟨hqPrime,hqTwo,hqEleven,hqSmall,hqDvd⟩ := eleven_extra_successor_of_periodic_row hRow hMod
  rw [he] at hqDvd
  exact core45_seed_divisor_successor_no_small_prime h hS hm4 he4 hb hCore hYPrime
    (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)) hqPrime hqTwo hqEleven hqSmall hqDvd

/-- The far profile lies in the extended sieve with the far exponent cap. -/
theorem core45_far_nine_single_eleven_half_in_extended_window {n b : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → t ∈ farExtendedSingleElevenCandidates := by
  intro P T G e t E hCount hNine hOne
  have hCommon := core45_nine_single_eleven_half_in_extended_window
    h hS hm4 he4 hb hCore hCount hNine hOne
  have hFar := (core45_far_nine_single_eleven_factor_refined_at_twenty
    h hS hm4 he4 hb hCore hAbsent hCount hNine hOne).2.2
  exact Finset.mem_filter.mpr ⟨hCommon, (Finset.mem_filter.mp hFar).2⟩

#print axioms core45_nine_single_eleven_half_in_extended_window
#print axioms core45_far_nine_single_eleven_half_in_extended_window

end OMA.Erdos1052Z11NineSingleElevenExtendedAtTwenty
