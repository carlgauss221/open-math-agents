import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageLegacy
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageLists
import Erdos1052Z11NearSevenLargeElevenIndexCatalog
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearSevenLargeElevenIndexCatalog (nearSevenLargeElevenPrimeIndices)
open private covered from Erdos1052Z11NearSevenLargeElevenSuccessorCoverageUpper
open private covered_of_legacy_mem from Erdos1052Z11NearSevenLargeElevenSuccessorCoverageLegacy

theorem near_eleven_mem_witness_or_survivor {t : ℕ}
    (ht : t ∈ nearSevenLargeElevenPrimeIndices) :
    t ∈ witnessTree.toList ∨ t ∈ survivorTree.toList := by
  have hCheck : covered t = true := by
    rw [nearSevenLargeElevenPrimeIndices] at ht
    rcases Finset.mem_union.mp ht with hLegacy | hTail
    · obtain ⟨hOld, hNoFurther⟩ := Finset.mem_sdiff.mp hLegacy
      exact covered_of_legacy_mem listed_extended_coverage_checked hOld hNoFurther
    · exact listed_tail_coverage_checked (List.mem_toFinset.mp hTail)
  rcases Bool.or_eq_true_iff.mp hCheck with hWitness | hSurvivor
  · exact Or.inl (CoreTree.mem_of_contains hWitness)
  · exact Or.inr (CoreTree.mem_of_contains hSurvivor)

#print axioms near_eleven_mem_witness_or_survivor
#print axioms survivor_indices_card

end OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage
