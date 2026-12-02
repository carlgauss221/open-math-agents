import Erdos1052Z11NearSingleElevenOriginalFacts
import Erdos1052Z11NearSingleElevenOverlapMembership
import Erdos1052Z11NearNineSingleElevenFactorAtTwenty
import Erdos1052Z11NearNineElevenSmallDivisorExclusions

namespace OMA.Erdos1052Z11NearSingleElevenRefinedAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearNineSingleElevenFactorAtTwenty
  (nearPrimeElevenHalfCandidates near_prime_eleven_half_candidates_length
    core45_near_nine_single_eleven_factor_at_twenty)
open OMA.Erdos1052Z11NearNineElevenSmallDivisorExclusions
  (excludedNearElevenHalfIndices core45_near_nine_eleven_half_avoids_small_divisor_rows)
open OMA.Erdos1052Z11NearSingleElevenDirectOverlap
  (singleElevenDirectOverlap single_eleven_direct_overlap_length single_eleven_direct_overlap_nodup)
open OMA.Erdos1052Z11NearSingleElevenOriginalFacts
  (mem_near_prime_eleven_half_candidates near_prime_eleven_half_candidates_nodup)
open OMA.Erdos1052Z11NearSingleElevenOverlapMembership (data_of_single_eleven_direct_overlap)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private theorem overlap_is_in_original : singleElevenDirectOverlap.toFinset ⊆ nearPrimeElevenHalfCandidates.toFinset := by
  intro t ht
  have h := (data_of_single_eleven_direct_overlap (List.mem_toFinset.mp ht)).1
  exact List.mem_toFinset.mpr (mem_near_prime_eleven_half_candidates.mpr h)

private theorem finset_difference_card_of_list_lengths {A B : List ℕ} {a b : ℕ}
    (hSub : B.toFinset ⊆ A.toFinset)
    (hANodup : A.Nodup) (hBNodup : B.Nodup)
    (hA : A.length = a) (hB : B.length = b) :
    (A.toFinset \ B.toFinset).card = a - b :=
  (Finset.card_sdiff_of_subset hSub).trans (congrArg₂ Nat.sub
    ((List.toFinset_card_of_nodup hANodup).trans hA)
    ((List.toFinset_card_of_nodup hBNodup).trans hB))

/-- The half-indices that survive both the successor rows and the direct-divisor rows. -/
def nearSingleElevenRefinedCandidates : Finset ℕ :=
  nearPrimeElevenHalfCandidates.toFinset \ singleElevenDirectOverlap.toFinset

theorem near_single_eleven_refined_candidates_card :
    nearSingleElevenRefinedCandidates.card = 2626 :=
  finset_difference_card_of_list_lengths overlap_is_in_original
    near_prime_eleven_half_candidates_nodup single_eleven_direct_overlap_nodup
    near_prime_eleven_half_candidates_length single_eleven_direct_overlap_length

/-- A single large factor of the eleven seed forces membership in the refined finite set. -/
theorem core45_near_nine_single_eleven_factor_refined_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 9 → E.card = 1 →
      n.factorization 11 / 2 ∈ nearSingleElevenRefinedCandidates := by
  intro P T G Y E hCount hNine hOne
  have hPrior := core45_near_nine_single_eleven_factor_at_twenty
    h hS hm4 he4 hb hCore hc hcD hCount hNine hOne
  have hNo := core45_near_nine_eleven_half_avoids_small_divisor_rows
    h hS hm4 he4 hb hCore hc hcD hCount hNine
  apply Finset.mem_sdiff.mpr
  refine ⟨List.mem_toFinset.mpr hPrior.2.2, ?_⟩
  intro hOverlap
  have hAll := (data_of_single_eleven_direct_overlap (List.mem_toFinset.mp hOverlap)).2
  exact hNo (show n.factorization 11 / 2 ∈ excludedNearElevenHalfIndices from hAll)

#print axioms near_single_eleven_refined_candidates_card
#print axioms core45_near_nine_single_eleven_factor_refined_at_twenty

end OMA.Erdos1052Z11NearSingleElevenRefinedAtTwenty
