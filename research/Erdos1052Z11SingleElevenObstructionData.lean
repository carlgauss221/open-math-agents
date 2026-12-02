import Erdos1052Z11SingleElevenObstructionDataPart00
import Erdos1052Z11SingleElevenObstructionDataPart01
import Erdos1052Z11SingleElevenObstructionDataPart02
import Erdos1052Z11SingleElevenObstructionDataPart03
import Erdos1052Z11SingleElevenObstructionDataPart04
import Erdos1052Z11SingleElevenObstructionDataPart05

namespace OMA.Erdos1052Z11SingleElevenObstructionData

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def block_191_47533 : DivisorBlock 191 47533 448 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 191) (mid := 21587) (hi := 47533)
    (m := 224) (n := 224) (check := singleElevenObstructionRowCheck) singleElevenObstructionsPart00 singleElevenObstructionsPart01 (by decide) (by decide)

private def block_71807_121238 : DivisorBlock 71807 121238 395 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 71807) (mid := 98953) (hi := 121238)
    (m := 224) (n := 171) (check := singleElevenObstructionRowCheck) singleElevenObstructionsPart03 singleElevenObstructionsPart04 (by decide) (by decide)

private def block_47533_121238 : DivisorBlock 47533 121238 619 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 47533) (mid := 71807) (hi := 121238)
    (m := 224) (n := 395) (check := singleElevenObstructionRowCheck) singleElevenObstructionsPart02 block_71807_121238 (by decide) (by decide)

private def farObstructions : DivisorBlock 191 121238 1067 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 191) (mid := 47533) (hi := 121238)
    (m := 448) (n := 619) (check := singleElevenObstructionRowCheck) block_191_47533 block_47533_121238 (by decide) (by decide)

def singleElevenObstructions : DivisorBlock 191 124934 1110 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 191) (mid := 121238) (hi := 124934)
    (m := 1067) (n := 43) (check := singleElevenObstructionRowCheck) farObstructions singleElevenObstructionsPart05 (by decide) (by decide)

/-- Eleven half-indices with a checked direct divisor or successor obstruction. -/
def singleElevenObstructionIndices : Finset ℕ := singleElevenObstructions.indices.toFinset

theorem single_eleven_obstructions_card : singleElevenObstructionIndices.card = 1110 := by
  unfold singleElevenObstructionIndices
  rw [List.toFinset_card_of_nodup singleElevenObstructions.indices_nodup,
    singleElevenObstructions.indices_length]

private theorem obstruction_index_bounds {lo hi count t : ℕ}
    {block : DivisorBlock lo hi count singleElevenObstructionRowCheck}
    (ht : t ∈ block.indices) : lo ≤ t ∧ t < hi := by
  obtain ⟨row, hRow, hEq⟩ := List.mem_map.mp ht
  obtain ⟨hLo, hHi, _⟩ := block.checked row hRow
  rw [← hEq]
  exact ⟨hLo,hHi⟩

private theorem obstruction_indices_append : singleElevenObstructions.indices =
    farObstructions.indices ++ singleElevenObstructionsPart05.indices := by
  change (farObstructions.rows ++ singleElevenObstructionsPart05.rows).map Prod.fst =
    farObstructions.rows.map Prod.fst ++ singleElevenObstructionsPart05.rows.map Prod.fst
  simp only [List.map_append]

private theorem filter_obstruction_indices_eq :
    singleElevenObstructionIndices.filter (fun t => t ≤ 121237) = farObstructions.indices.toFinset := by
  ext t
  simp only [singleElevenObstructionIndices, Finset.mem_filter, List.mem_toFinset,
    obstruction_indices_append, List.mem_append]
  constructor
  · rintro ⟨hFar | hTail, hUpper⟩
    · exact hFar
    · have hLower := (obstruction_index_bounds (block := singleElevenObstructionsPart05) hTail).1
      omega
  · intro hFar
    exact ⟨Or.inl hFar, Nat.le_of_lt_succ (obstruction_index_bounds (block := farObstructions) hFar).2⟩

theorem single_eleven_far_obstructions_card :
    (singleElevenObstructionIndices.filter (fun t => t ≤ 121237)).card = 1067 := by
  rw [filter_obstruction_indices_eq, List.toFinset_card_of_nodup farObstructions.indices_nodup,
    farObstructions.indices_length]

#print axioms singleElevenObstructions
#print axioms single_eleven_obstructions_card
#print axioms single_eleven_far_obstructions_card

end OMA.Erdos1052Z11SingleElevenObstructionData
