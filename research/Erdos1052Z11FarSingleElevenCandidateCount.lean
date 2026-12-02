import Erdos1052Z11NearSingleElevenRefinedAtTwenty
import Erdos1052Z11FarSingleElevenHighCounts

namespace OMA.Erdos1052Z11FarSingleElevenCandidateCount

open OMA.Erdos1052Z11NearSingleElevenRefinedAtTwenty
  (nearSingleElevenRefinedCandidates near_single_eleven_refined_candidates_card)
open OMA.Erdos1052Z11NearNineSingleElevenFactorAtTwenty (nearPrimeElevenHalfCandidates)
open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck
  (nearPrimeElevenIndexPass nearPrimeElevenIndexRange)
open OMA.Erdos1052Z11NearSingleElevenOriginalFacts (mem_near_prime_eleven_half_candidates)
open OMA.Erdos1052Z11NearSingleElevenDirectOverlap (singleElevenDirectOverlap)
open OMA.Erdos1052Z11NearSingleElevenOverlapMembership (data_of_single_eleven_direct_overlap)
open OMA.Erdos1052Z11FarSingleElevenHighCounts
  (highOriginal highOverlap high_original_card high_overlap_card mem_high_overlap card_filter_le_of_high)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 400000

/-- Restrict the single-factor eleven candidates to the far half-index bound. -/
def farSingleElevenRefinedCandidates : Finset ℕ :=
  nearSingleElevenRefinedCandidates.filter (fun t => t ≤ 121237)

private theorem index_range_mem {start length t : ℕ} :
    t ∈ nearPrimeElevenIndexRange start length ↔
      (start ≤ t ∧ t < start + length) ∧ nearPrimeElevenIndexPass t = true := by
  simp only [nearPrimeElevenIndexRange, List.mem_filter, List.mem_range'_1]

private theorem mem_high_original {t : ℕ} :
    t ∈ highOriginal.toFinset ↔ t ∈ nearPrimeElevenHalfCandidates.toFinset ∧ 121237 < t := by
  have hHigh : t ∈ highOriginal.toFinset ↔
      (121238 ≤ t ∧ t < 121238 + 3696) ∧ nearPrimeElevenIndexPass t = true :=
    List.mem_toFinset.trans (index_range_mem (start := 121238) (length := 3696))
  have hOriginal : t ∈ nearPrimeElevenHalfCandidates.toFinset ↔
      191 ≤ t ∧ t ≤ 124933 ∧ nearPrimeElevenIndexPass t = true :=
    List.mem_toFinset.trans mem_near_prime_eleven_half_candidates
  have hCut : ((121238 ≤ t ∧ t < 121238 + 3696) ∧ nearPrimeElevenIndexPass t = true) ↔
      (191 ≤ t ∧ t ≤ 124933 ∧ nearPrimeElevenIndexPass t = true) ∧ 121237 < t := by
    constructor
    · rintro ⟨⟨hLo, hHi⟩, hPass⟩
      exact ⟨⟨by omega, by omega, hPass⟩, by omega⟩
    · rintro ⟨⟨_, hHi, hPass⟩, hLo⟩
      exact ⟨⟨by omega, by omega⟩, hPass⟩
  exact hHigh.trans (hCut.trans (and_congr hOriginal.symm Iff.rfl))

private theorem high_overlap_subset : highOverlap.toFinset ⊆ highOriginal.toFinset := by
  intro t ht
  obtain ⟨hOverlap, hLo⟩ := mem_high_overlap.mp ht
  have hData := (data_of_single_eleven_direct_overlap (List.mem_toFinset.mp hOverlap)).1
  exact mem_high_original.mpr
    ⟨List.mem_toFinset.mpr (mem_near_prime_eleven_half_candidates.mpr hData), hLo⟩

private theorem filter_sdiff_above (A B : Finset ℕ) (c : ℕ) :
    (A \ B).filter (fun t => c < t) =
      A.filter (fun t => c < t) \ B.filter (fun t => c < t) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  tauto

private theorem refined_high_eq : nearSingleElevenRefinedCandidates.filter (fun t => 121237 < t) =
    highOriginal.toFinset \ highOverlap.toFinset := by
  have hOriginal : nearPrimeElevenHalfCandidates.toFinset.filter (fun t => 121237 < t) =
      highOriginal.toFinset :=
    Finset.ext fun t => Finset.mem_filter.trans (mem_high_original (t := t)).symm
  have hOverlap : singleElevenDirectOverlap.toFinset.filter (fun t => 121237 < t) =
      highOverlap.toFinset :=
    Finset.ext fun t => Finset.mem_filter.trans (mem_high_overlap (t := t)).symm
  exact (filter_sdiff_above nearPrimeElevenHalfCandidates.toFinset
    singleElevenDirectOverlap.toFinset 121237).trans
    (congrArg₂ (fun A B : Finset ℕ => A \ B) hOriginal hOverlap)

private theorem refined_high_card :
    (nearSingleElevenRefinedCandidates.filter (fun t => 121237 < t)).card = 83 :=
  (congrArg Finset.card refined_high_eq).trans
    ((Finset.card_sdiff_of_subset high_overlap_subset).trans
      (congrArg₂ Nat.sub high_original_card high_overlap_card))

theorem far_single_eleven_refined_candidates_card : farSingleElevenRefinedCandidates.card = 2543 :=
  card_filter_le_of_high (A := nearSingleElevenRefinedCandidates)
    near_single_eleven_refined_candidates_card refined_high_card

#print axioms far_single_eleven_refined_candidates_card

end OMA.Erdos1052Z11FarSingleElevenCandidateCount
