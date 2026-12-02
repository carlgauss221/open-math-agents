import Erdos1052Z11NineSingleElevenFermatCoverage
import Erdos1052Z11NineSingleEleven6500CoverageChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSingleEleven6500Coverage

open OMA.Erdos1052Z11SingleElevenFinalCandidates (singleElevenFinalCandidates)
open OMA.Erdos1052Z11NineSingleEleven6500Indices (singleEleven6500Indices)
open OMA.Erdos1052Z11NearSingleElevenOriginalFacts (mem_near_prime_eleven_half_candidates)
open OMA.Erdos1052Z11NearSingleElevenDirectOverlap (singleElevenIndexAllowed singleElevenDirectOverlap)
open private old_part_subset obstruction_part_subset from Erdos1052Z11NineSingleElevenFermatCoverage

set_option Elab.async false
set_option maxRecDepth 18000

/-- Every remaining index between 5001 and 6546 appears in the Fermat list. -/
theorem mem_single_eleven_6500_indices {t : ℕ}
    (ht : t ∈ singleElevenFinalCandidates) (hLo : 5001 ≤ t) (hHi : t ≤ 6546) :
    t ∈ singleEleven6500Indices := by
  obtain ⟨hExtended, hNotObstruction⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨hRefined, hExtra⟩ := Finset.mem_filter.mp hExtended
  obtain ⟨hOriginal, hNotOverlap⟩ := Finset.mem_sdiff.mp hRefined
  obtain ⟨hLower, hUpper, hOld⟩ :=
    mem_near_prime_eleven_half_candidates.mp (List.mem_toFinset.mp hOriginal)
  have hAllowed : singleElevenIndexAllowed t = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hLower, hUpper⟩, hOld⟩
  rcases single_eleven_6500_index_coverage hLo hHi hOld hExtra with hOldDirect | hObstruction | hFermat
  · have hExcluded := old_part_subset hOldDirect
    obtain ⟨row, hMem, hEq⟩ := List.mem_map.mp hExcluded
    have hRowAllowed : singleElevenIndexAllowed row.1 = true := hEq.symm ▸ hAllowed
    have hOverlap : t ∈ singleElevenDirectOverlap :=
      List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨hMem, hRowAllowed⟩, hEq⟩
    exact (hNotOverlap (List.mem_toFinset.mpr hOverlap)).elim
  · exact (hNotObstruction (List.mem_toFinset.mpr (obstruction_part_subset hObstruction))).elim
  · exact hFermat

#print axioms mem_single_eleven_6500_indices

end OMA.Erdos1052Z11NineSingleEleven6500Coverage
