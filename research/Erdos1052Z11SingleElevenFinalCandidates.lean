import Erdos1052Z11SingleElevenObstructionDisjoint
import Erdos1052Z11NineExtendedElevenRemainingWindow
import Erdos1052Z11NineSingleElevenExtendedCount
import Erdos1052Z11NearSingleElevenOriginalFacts

namespace OMA.Erdos1052Z11SingleElevenFinalCandidates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor (core45_seed_divisor_successor_no_small_prime)
open OMA.Erdos1052Z11NearNineElevenSmallDivisorExclusions (excludedNearElevenHalfIndices)
open OMA.Erdos1052Z11NearElevenSmallDivisorData (nearElevenSmallDivisorRows)
open OMA.Erdos1052Z11NearSingleElevenDirectOverlap (singleElevenIndexAllowed singleElevenDirectOverlap)
open OMA.Erdos1052Z11NearSingleElevenOriginalFacts (mem_near_prime_eleven_half_candidates)
open OMA.Erdos1052Z11NearSingleElevenRefinedAtTwenty (nearSingleElevenRefinedCandidates)
open OMA.Erdos1052Z11NineExtendedElevenRemainingWindow (core45_nine_eleven_half_avoids_checked_divisor)
open OMA.Erdos1052Z11NineSingleElevenExtendedAtTwenty
open OMA.Erdos1052Z11NineSingleElevenExtendedCount
open OMA.Erdos1052Z11SingleElevenObstructionData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

private theorem obstruction_row {t : ℕ} (ht : t ∈ singleElevenObstructionIndices) :
    ∃ r, singleElevenObstructionRowCheck (t,r) = true := by
  change t ∈ singleElevenObstructions.indices.toFinset at ht
  obtain ⟨⟨s,r⟩,hRow,hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  change s = t at hEq
  subst s
  exact ⟨r,(singleElevenObstructions.checked (t,r) hRow).2.2⟩

private theorem obstructions_subset :
    singleElevenObstructionIndices ⊆ extendedSingleElevenCandidates := by
  intro t ht
  obtain ⟨r,hRow⟩ := obstruction_row ht
  obtain ⟨hAllowed,hExtra⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hRow).1
  obtain ⟨hBounds,hOld⟩ := Bool.and_eq_true_iff.mp hAllowed
  obtain ⟨hLo,hHi⟩ : 191 ≤ t ∧ t ≤ 124933 := of_decide_eq_true hBounds
  have hNotOverlap : t ∉ singleElevenDirectOverlap.toFinset := by
    intro hOverlap
    have hExcluded : t ∈ excludedNearElevenHalfIndices.toFinset := by
      obtain ⟨row,hFilter,hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hOverlap)
      have hSource := (List.mem_filter.mp hFilter).1
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨row,hSource,hEq⟩)
    exact Finset.disjoint_left.mp single_eleven_obstructions_disjoint ht hExcluded
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
    ⟨List.mem_toFinset.mpr (mem_near_prime_eleven_half_candidates.mpr ⟨hLo,hHi,hOld⟩),
      hNotOverlap⟩,hExtra⟩

/-- The common single-factor half-indices after the additional divisor checks. -/
def singleElevenFinalCandidates : Finset ℕ :=
  extendedSingleElevenCandidates \ singleElevenObstructionIndices

/-- The same checks with the far profile's exponent bound. -/
def singleElevenFinalFarCandidates : Finset ℕ :=
  farExtendedSingleElevenCandidates \ (singleElevenObstructionIndices.filter (fun t => t ≤ 121237))

theorem single_eleven_final_candidates_card : singleElevenFinalCandidates.card = 993 := by
  unfold singleElevenFinalCandidates
  rw [Finset.card_sdiff_of_subset obstructions_subset,
    extended_single_eleven_candidates_card, single_eleven_obstructions_card]

private theorem far_obstructions_subset :
    singleElevenObstructionIndices.filter (fun t => t ≤ 121237) ⊆
      farExtendedSingleElevenCandidates := by
  intro t ht
  obtain ⟨hIndex,hCap⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨obstructions_subset hIndex,hCap⟩

theorem single_eleven_final_far_candidates_card : singleElevenFinalFarCandidates.card = 966 := by
  unfold singleElevenFinalFarCandidates
  rw [Finset.card_sdiff_of_subset far_obstructions_subset,
    far_extended_single_eleven_candidates_card, single_eleven_far_obstructions_card]

private theorem core45_nine_single_eleven_avoids_obstructions {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 1 → t ∉ singleElevenObstructionIndices := by
  intro P T G e t Y E hCount hNine hOne hIndex
  obtain ⟨r,hRow⟩ := obstruction_row hIndex
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hRow).2 with hDirect | hSuccessor
  · exact core45_nine_eleven_half_avoids_checked_divisor h hS hm4 he4 hb hCore
      hCount hNine hDirect rfl
  obtain ⟨hLower,hOdd,hNoEleven,hUpper,hDvd⟩ := fast_eleven_successor_row_sound hSuccessor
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
  rw [he] at hDvd
  let q := r.minFac
  have hqPrime : q.Prime := Nat.minFac_prime (by omega : r ≠ 1)
  have hqDvd : q ∣ r := Nat.minFac_dvd r
  have hqSmall : q < 907039141 := (Nat.le_of_dvd (by omega : 0 < r) hqDvd).trans_lt hUpper
  have hqTwo : q ≠ 2 := by
    intro hTwo
    rw [hTwo] at hqDvd
    have hMod := Nat.dvd_iff_mod_eq_zero.mp hqDvd
    have hOddMod := Nat.odd_iff.mp hOdd
    omega
  have hqEleven : q ≠ 11 := by
    intro hEleven
    exact hNoEleven (hEleven ▸ hqDvd)
  exact core45_seed_divisor_successor_no_small_prime h hS hm4 he4 hb hCore hYPrime
    (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)) hqPrime hqTwo hqEleven hqSmall
    (hqDvd.trans hDvd)

/-- A single large eleven factor forces one of the 993 common half-indices. -/
theorem core45_nine_single_eleven_half_in_final_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let t := e / 2
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → t ∈ singleElevenFinalCandidates := by
  intro P T G e t E hCount hNine hOne
  exact Finset.mem_sdiff.mpr ⟨
    core45_nine_single_eleven_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine hOne,
    core45_nine_single_eleven_avoids_obstructions h hS hm4 he4 hb hCore hCount hNine hOne⟩

/-- The far profile restricts the same half-index to 966 possibilities. -/
theorem core45_far_nine_single_eleven_half_in_final_window {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 1 → t ∈ singleElevenFinalFarCandidates := by
  intro P T G e t E hCount hNine hOne
  refine Finset.mem_sdiff.mpr ⟨core45_far_nine_single_eleven_half_in_extended_window
    h hS hm4 he4 hb hCore hAbsent hCount hNine hOne, ?_⟩
  exact fun hIndex => core45_nine_single_eleven_avoids_obstructions
    h hS hm4 he4 hb hCore hCount hNine hOne (Finset.mem_of_mem_filter _ hIndex)

#print axioms single_eleven_final_candidates_card
#print axioms single_eleven_final_far_candidates_card
#print axioms core45_nine_single_eleven_half_in_final_window
#print axioms core45_far_nine_single_eleven_half_in_final_window

end OMA.Erdos1052Z11SingleElevenFinalCandidates
