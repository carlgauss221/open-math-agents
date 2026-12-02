import Erdos1052Z11SingleElevenFinalCandidates
import Erdos1052Z11NineSingleElevenFermatCoverageChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSingleElevenFermatCoverage

open OMA.Erdos1052Z11SingleElevenFinalCandidates (singleElevenFinalCandidates)
open OMA.Erdos1052Z11NineSingleElevenFermatIndices (singleElevenFermatIndices)
open OMA.Erdos1052Z11NearSingleElevenOriginalFacts (mem_near_prime_eleven_half_candidates)
open OMA.Erdos1052Z11NearNineElevenSmallDivisorExclusions (excludedNearElevenHalfIndices)
open OMA.Erdos1052Z11NearSingleElevenDirectOverlap (singleElevenIndexAllowed singleElevenDirectOverlap)
open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearElevenSmallDivisorData
  (nearElevenSmallDivisorRows divisorRowsPart00 divisorRowsPart01)
open OMA.Erdos1052Z11SingleElevenObstructionData
  (singleElevenObstructions singleElevenObstructionsPart00 singleElevenObstructionsPart01
    singleElevenObstructionsPart05)
open private nearElevenSmallDivisorRowsLeft nearElevenSmallDivisorRowsRight
  nearElevenSmallDivisorRowsLeftLeft nearElevenSmallDivisorRowsLeftRight
  nearElevenSmallDivisorRowsLeftLeftLeft nearElevenSmallDivisorRowsLeftLeftRight
  from Erdos1052Z11NearElevenSmallDivisorData
open private farObstructions block_191_47533 block_47533_121238
  from Erdos1052Z11SingleElevenObstructionData

set_option Elab.async false
set_option maxRecDepth 18000

private theorem mem_append_indices_left {lo mid hi m n : ℕ} {check : ℕ × ℕ → Bool}
    (left : DivisorBlock lo mid m check) (right : DivisorBlock mid hi n check)
    (hLeft : lo ≤ mid) (hRight : mid ≤ hi) {t : ℕ} (ht : t ∈ left.indices) :
    t ∈ (left.append right hLeft hRight).indices := by
  change t ∈ (left.rows ++ right.rows).map Prod.fst
  rw [List.map_append]
  exact List.mem_append.mpr (Or.inl ht)

private theorem old_part_subset {t : ℕ} (ht : t ∈ divisorRowsPart00.indices) :
    t ∈ excludedNearElevenHalfIndices := by
  have hDeep : t ∈ nearElevenSmallDivisorRowsLeftLeftLeft.indices :=
    mem_append_indices_left divisorRowsPart00 divisorRowsPart01 (by decide) (by decide) ht
  have hMiddle : t ∈ nearElevenSmallDivisorRowsLeftLeft.indices :=
    mem_append_indices_left nearElevenSmallDivisorRowsLeftLeftLeft nearElevenSmallDivisorRowsLeftLeftRight
      (by decide) (by decide) hDeep
  have hLeft : t ∈ nearElevenSmallDivisorRowsLeft.indices :=
    mem_append_indices_left nearElevenSmallDivisorRowsLeftLeft nearElevenSmallDivisorRowsLeftRight
      (by decide) (by decide) hMiddle
  exact mem_append_indices_left nearElevenSmallDivisorRowsLeft nearElevenSmallDivisorRowsRight
    (by decide) (by decide) hLeft

private theorem obstruction_part_subset {t : ℕ} (ht : t ∈ singleElevenObstructionsPart00.indices) :
    t ∈ singleElevenObstructions.indices := by
  have hLower : t ∈ block_191_47533.indices :=
    mem_append_indices_left singleElevenObstructionsPart00 singleElevenObstructionsPart01
      (by decide) (by decide) ht
  have hFar : t ∈ farObstructions.indices :=
    mem_append_indices_left block_191_47533 block_47533_121238 (by decide) (by decide) hLower
  exact mem_append_indices_left farObstructions singleElevenObstructionsPart05 (by decide) (by decide) hFar

/-- Every remaining index between 246 and 5000 appears in the Fermat list. -/
theorem mem_single_eleven_fermat_indices_of_small {t : ℕ}
    (ht : t ∈ singleElevenFinalCandidates) (hLo : 246 ≤ t) (hHi : t ≤ 5000) :
    t ∈ singleElevenFermatIndices := by
  obtain ⟨hExtended, hNotObstruction⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨hRefined, hExtra⟩ := Finset.mem_filter.mp hExtended
  obtain ⟨hOriginal, hNotOverlap⟩ := Finset.mem_sdiff.mp hRefined
  obtain ⟨hLower, hUpper, hOld⟩ :=
    mem_near_prime_eleven_half_candidates.mp (List.mem_toFinset.mp hOriginal)
  have hAllowed : singleElevenIndexAllowed t = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hLower, hUpper⟩, hOld⟩
  rcases single_eleven_small_index_coverage hLo hHi hOld hExtra with hOldDirect | hObstruction | hFermat
  · have hExcluded := old_part_subset hOldDirect
    obtain ⟨row, hMem, hEq⟩ := List.mem_map.mp hExcluded
    have hRowAllowed : singleElevenIndexAllowed row.1 = true := hEq.symm ▸ hAllowed
    have hOverlap : t ∈ singleElevenDirectOverlap :=
      List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨hMem, hRowAllowed⟩, hEq⟩
    exact (hNotOverlap (List.mem_toFinset.mpr hOverlap)).elim
  · exact (hNotObstruction (List.mem_toFinset.mpr (obstruction_part_subset hObstruction))).elim
  · exact hFermat

#print axioms mem_single_eleven_fermat_indices_of_small

end OMA.Erdos1052Z11NineSingleElevenFermatCoverage
