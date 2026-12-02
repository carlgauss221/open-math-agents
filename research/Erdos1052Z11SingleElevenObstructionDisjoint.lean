import Erdos1052Z11SortedIndexDisjoint
import Erdos1052Z11SingleElevenObstructionData
import Erdos1052Z11NearNineElevenSmallDivisorExclusions
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleElevenObstructionData

open OMA.Erdos1052Z11SortedIndexDisjoint
  (checkDisjointIncreasing disjoint_toFinset_of_check)
open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearElevenSmallDivisorData
open OMA.Erdos1052Z11NearNineElevenSmallDivisorExclusions (excludedNearElevenHalfIndices)
open private nearElevenSmallDivisorRowsLeftLeftLeft nearElevenSmallDivisorRowsLeftLeftRight
  nearElevenSmallDivisorRowsLeftLeft nearElevenSmallDivisorRowsLeftRightLeft
  nearElevenSmallDivisorRowsLeftRightRight nearElevenSmallDivisorRowsLeftRight
  nearElevenSmallDivisorRowsLeft nearElevenSmallDivisorRowsRightLeftLeft
  nearElevenSmallDivisorRowsRightLeftRight nearElevenSmallDivisorRowsRightLeft
  nearElevenSmallDivisorRowsRightRight nearElevenSmallDivisorRowsRight
  from Erdos1052Z11NearElevenSmallDivisorData

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000

private def singleIndicesIn (lo hi : ℕ) : List ℕ :=
  singleElevenObstructions.indices.filter (fun i => decide (lo ≤ i ∧ i < hi))

private theorem index_bounds {lo hi count : ℕ} {check : ℕ × ℕ → Bool}
    (block : DivisorBlock lo hi count check) {i : ℕ} (hIndex : i ∈ block.indices.toFinset) :
    lo ≤ i ∧ i < hi := by
  have hMem : i ∈ block.rows.map Prod.fst := List.mem_toFinset.mp hIndex
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hMem
  obtain ⟨hLo,hHi,_⟩ := block.checked row hRow
  exact ⟨hLo,hHi⟩

private theorem disjoint_of_interval_check {lo hi count fuel : ℕ}
    (block : DivisorBlock lo hi count)
    (hCheck : checkDisjointIncreasing fuel (singleIndicesIn lo hi) block.indices = true) :
    Disjoint singleElevenObstructionIndices block.indices.toFinset := by
  have hNew : singleElevenObstructions.indices.Pairwise (· < ·) :=
    List.pairwise_map.mpr singleElevenObstructions.ordered
  have hNewIn : (singleIndicesIn lo hi).Pairwise (· < ·) :=
    hNew.filter (fun i => decide (lo ≤ i ∧ i < hi))
  have hOld : block.indices.Pairwise (· < ·) := List.pairwise_map.mpr block.ordered
  have hDisjoint := disjoint_toFinset_of_check hNewIn hOld hCheck
  refine Finset.disjoint_left.mpr ?_
  intro i hiNew hiOld
  have hiIn : i ∈ singleIndicesIn lo hi :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hiNew, decide_eq_true (index_bounds block hiOld)⟩
  exact Finset.disjoint_left.mp hDisjoint (List.mem_toFinset.mpr hiIn) hiOld

private theorem disjoint_of_interval_lower_bound {lo hi count : ℕ}
    (block : DivisorBlock lo hi count) (hLo : 124934 ≤ lo) :
    Disjoint singleElevenObstructionIndices block.indices.toFinset := by
  refine Finset.disjoint_left.mpr ?_
  intro i hiNew hiOld
  have hiLower : 124934 ≤ i := hLo.trans (index_bounds block hiOld).1
  have hiUpper : i < 124934 := (index_bounds singleElevenObstructions hiNew).2
  exact (Nat.not_lt_of_ge hiLower) hiUpper

private theorem disjoint_of_append {lo mid hi leftCount rightCount : ℕ}
    {left : DivisorBlock lo mid leftCount} {right : DivisorBlock mid hi rightCount}
    (hLo : lo ≤ mid) (hHi : mid ≤ hi)
    (hLeft : Disjoint singleElevenObstructionIndices left.indices.toFinset)
    (hRight : Disjoint singleElevenObstructionIndices right.indices.toFinset) :
    Disjoint singleElevenObstructionIndices (left.append right hLo hHi).indices.toFinset := by
  refine Finset.disjoint_left.mpr ?_
  intro i hiNew hiOld
  have hiOldList : i ∈ (left.rows ++ right.rows).map Prod.fst := List.mem_toFinset.mp hiOld
  rw [List.map_append] at hiOldList
  rcases List.mem_append.mp hiOldList with hiLeft | hiRight
  · exact Finset.disjoint_left.mp hLeft hiNew (List.mem_toFinset.mpr hiLeft)
  · exact Finset.disjoint_left.mp hRight hiNew (List.mem_toFinset.mpr hiRight)

private theorem checkBlock0 :
    checkDisjointIncreasing 1243 (singleIndicesIn 191 21247)
      nearElevenSmallDivisorRowsLeftLeftLeft.indices = true := by decide +kernel

private theorem disjointBlock0 : Disjoint singleElevenObstructionIndices nearElevenSmallDivisorRowsLeftLeftLeft.indices.toFinset :=
  disjoint_of_interval_check nearElevenSmallDivisorRowsLeftLeftLeft checkBlock0

private theorem checkBlock1 :
    checkDisjointIncreasing 1253 (singleIndicesIn 21247 47497)
      nearElevenSmallDivisorRowsLeftLeftRight.indices = true := by decide +kernel

private theorem disjointBlock1 : Disjoint singleElevenObstructionIndices nearElevenSmallDivisorRowsLeftLeftRight.indices.toFinset :=
  disjoint_of_interval_check nearElevenSmallDivisorRowsLeftLeftRight checkBlock1

private theorem checkBlock2 :
    checkDisjointIncreasing 1295 (singleIndicesIn 47497 76679)
      nearElevenSmallDivisorRowsLeftRightLeft.indices = true := by decide +kernel

private theorem disjointBlock2 : Disjoint singleElevenObstructionIndices nearElevenSmallDivisorRowsLeftRightLeft.indices.toFinset :=
  disjoint_of_interval_check nearElevenSmallDivisorRowsLeftRightLeft checkBlock2

private theorem checkBlock3 :
    checkDisjointIncreasing 1258 (singleIndicesIn 76679 107273)
      nearElevenSmallDivisorRowsLeftRightRight.indices = true := by decide +kernel

private theorem disjointBlock3 : Disjoint singleElevenObstructionIndices nearElevenSmallDivisorRowsLeftRightRight.indices.toFinset :=
  disjoint_of_interval_check nearElevenSmallDivisorRowsLeftRightRight checkBlock3

private theorem checkBlock4 :
    checkDisjointIncreasing 1181 (singleIndicesIn 107273 138977)
      nearElevenSmallDivisorRowsRightLeftLeft.indices = true := by decide +kernel

private theorem disjointBlock4 : Disjoint singleElevenObstructionIndices nearElevenSmallDivisorRowsRightLeftLeft.indices.toFinset :=
  disjoint_of_interval_check nearElevenSmallDivisorRowsRightLeftLeft checkBlock4

private theorem disjointRightLeftRight :
    Disjoint singleElevenObstructionIndices nearElevenSmallDivisorRowsRightLeftRight.indices.toFinset :=
  disjoint_of_interval_lower_bound nearElevenSmallDivisorRowsRightLeftRight (by decide)

private theorem disjointRightRight :
    Disjoint singleElevenObstructionIndices nearElevenSmallDivisorRowsRightRight.indices.toFinset :=
  disjoint_of_interval_lower_bound nearElevenSmallDivisorRowsRightRight (by decide)

private theorem disjointLeftLeft :
    Disjoint singleElevenObstructionIndices nearElevenSmallDivisorRowsLeftLeft.indices.toFinset :=
  disjoint_of_append (left := nearElevenSmallDivisorRowsLeftLeftLeft)
    (right := nearElevenSmallDivisorRowsLeftLeftRight) (by decide) (by decide)
    disjointBlock0 disjointBlock1

private theorem disjointLeftRight :
    Disjoint singleElevenObstructionIndices nearElevenSmallDivisorRowsLeftRight.indices.toFinset :=
  disjoint_of_append (left := nearElevenSmallDivisorRowsLeftRightLeft)
    (right := nearElevenSmallDivisorRowsLeftRightRight) (by decide) (by decide)
    disjointBlock2 disjointBlock3

private theorem disjointLeft :
    Disjoint singleElevenObstructionIndices nearElevenSmallDivisorRowsLeft.indices.toFinset :=
  disjoint_of_append (left := nearElevenSmallDivisorRowsLeftLeft)
    (right := nearElevenSmallDivisorRowsLeftRight) (by decide) (by decide)
    disjointLeftLeft disjointLeftRight

private theorem disjointRightLeft :
    Disjoint singleElevenObstructionIndices nearElevenSmallDivisorRowsRightLeft.indices.toFinset :=
  disjoint_of_append (left := nearElevenSmallDivisorRowsRightLeftLeft)
    (right := nearElevenSmallDivisorRowsRightLeftRight) (by decide) (by decide)
    disjointBlock4 disjointRightLeftRight

private theorem disjointRight :
    Disjoint singleElevenObstructionIndices nearElevenSmallDivisorRowsRight.indices.toFinset :=
  disjoint_of_append (left := nearElevenSmallDivisorRowsRightLeft)
    (right := nearElevenSmallDivisorRowsRightRight) (by decide) (by decide)
    disjointRightLeft disjointRightRight

/-- The additional single-seed obstructions are disjoint from the earlier divisor table. -/
theorem single_eleven_obstructions_disjoint :
    Disjoint singleElevenObstructionIndices excludedNearElevenHalfIndices.toFinset :=
  disjoint_of_append (left := nearElevenSmallDivisorRowsLeft)
    (right := nearElevenSmallDivisorRowsRight) (by decide) (by decide)
    disjointLeft disjointRight

#print axioms single_eleven_obstructions_disjoint

end OMA.Erdos1052Z11SingleElevenObstructionData
