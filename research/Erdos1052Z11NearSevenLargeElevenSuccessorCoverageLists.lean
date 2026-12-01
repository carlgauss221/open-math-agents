import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageExtended00
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageExtended01
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageExtended02
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageExtended03
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageExtended04
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageExtended05
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageExtended06
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageExtended07
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageExtended08
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageExtended09
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageExtended10
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageExtended11
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageExtended12
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageExtended13
import Erdos1052Z11SixLargeElevenHalfIndexCounts
import Erdos1052Z11ElevenHalfIndex62317Tail

namespace OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
  (additionalElevenSurvivors61390 extraElevenSurvivorBlock)
open OMA.Erdos1052Z11ElevenHalfIndex62317Tail (elevenHalfTailSurvivors62317)

set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

private theorem eleven_extended_lists_checked (i : Fin 14) : (extraElevenSurvivorBlock i).all
    (fun t => witnessTree.contains t || survivorTree.contains t) = true := by
  fin_cases i
  · exact eleven_extended_list_checked_00
  · exact eleven_extended_list_checked_01
  · exact eleven_extended_list_checked_02
  · exact eleven_extended_list_checked_03
  · exact eleven_extended_list_checked_04
  · exact eleven_extended_list_checked_05
  · exact eleven_extended_list_checked_06
  · exact eleven_extended_list_checked_07
  · exact eleven_extended_list_checked_08
  · exact eleven_extended_list_checked_09
  · exact eleven_extended_list_checked_10
  · exact eleven_extended_list_checked_11
  · exact eleven_extended_list_checked_12
  · exact eleven_extended_list_checked_13

theorem listed_extended_coverage_checked {t : ℕ} (ht : t ∈ additionalElevenSurvivors61390) :
    (witnessTree.contains t || survivorTree.contains t) = true := by
  rw [additionalElevenSurvivors61390] at ht
  obtain ⟨i,hi,hMem⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ht)
  exact List.all_eq_true.mp (eleven_extended_lists_checked ⟨i,List.mem_range.mp hi⟩) t hMem

theorem listed_tail_coverage_checked {t : ℕ} (ht : t ∈ elevenHalfTailSurvivors62317) :
    (witnessTree.contains t || survivorTree.contains t) = true :=
  List.all_eq_true.mp (by decide +kernel : elevenHalfTailSurvivors62317.all
    (fun t => witnessTree.contains t || survivorTree.contains t) = true) t ht

theorem survivor_indices_card : survivorIndices.card = 868 := by
  have hValid : survivorTree.valid 0 62318 = true := by decide +kernel
  obtain ⟨hLength,hOrder,_⟩ := CoreTree.valid_spec hValid
  have hNodup : survivorTree.toList.Nodup := hOrder.imp Nat.ne_of_lt
  exact (List.toFinset_card_of_nodup hNodup).trans (hLength.trans rfl)

#print axioms listed_extended_coverage_checked
#print axioms listed_tail_coverage_checked
#print axioms survivor_indices_card

end OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage
