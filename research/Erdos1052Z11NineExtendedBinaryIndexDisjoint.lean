import Erdos1052Z11SortedIndexDisjoint
import Erdos1052Z11NineExtendedBinaryDivisorData
import Erdos1052Z11NearNineBinarySmallDivisorExclusions
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineExtendedBinaryDivisorData

open OMA.Erdos1052Z11SortedIndexDisjoint
  (checkDisjointIncreasing disjoint_toFinset_of_check)
open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearBinarySmallDivisorCheck (binarySmallDivisorRowCheck)
open OMA.Erdos1052Z11NearBinarySmallDivisorData
open OMA.Erdos1052Z11NearNineBinarySmallDivisorExclusions (excludedNearBinaryHalfIndices)

open private nearBinarySmallDivisorRowsLeftLeftRight nearBinarySmallDivisorRowsLeftLeft
  nearBinarySmallDivisorRowsLeftRightRight nearBinarySmallDivisorRowsLeftRight
  nearBinarySmallDivisorRowsLeft nearBinarySmallDivisorRowsRightLeft
  nearBinarySmallDivisorRowsRightRightLeft nearBinarySmallDivisorRowsRightRightRight
  nearBinarySmallDivisorRowsRightRight nearBinarySmallDivisorRowsRight
  from Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000

private def extendedIndicesIn (lo hi : ℕ) : List ℕ :=
  extendedBinaryRows.indices.filter (fun i => decide (lo ≤ i ∧ i < hi))

private theorem disjoint_of_interval_check {lo hi count fuel : ℕ}
    (block : DivisorBlock lo hi count binarySmallDivisorRowCheck)
    (hCheck : checkDisjointIncreasing fuel (extendedIndicesIn lo hi) block.indices = true) :
    Disjoint extendedBinaryIndices block.indices.toFinset := by
  have hNew : extendedBinaryRows.indices.Pairwise (· < ·) :=
    List.pairwise_map.mpr extendedBinaryRows.ordered
  have hNewIn : (extendedIndicesIn lo hi).Pairwise (· < ·) :=
    hNew.filter (fun i => decide (lo ≤ i ∧ i < hi))
  have hOld : block.indices.Pairwise (· < ·) := List.pairwise_map.mpr block.ordered
  have hDisjoint := disjoint_toFinset_of_check hNewIn hOld hCheck
  refine Finset.disjoint_left.mpr ?_
  intro i hiNew hiOld
  have hiOldList : i ∈ block.rows.map Prod.fst := List.mem_toFinset.mp hiOld
  obtain ⟨row, hRow, hi⟩ := List.mem_map.mp hiOldList
  subst i
  obtain ⟨hLo, hHi, _⟩ := block.checked row hRow
  have hiIn : row.1 ∈ extendedIndicesIn lo hi :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hiNew, decide_eq_true ⟨hLo,hHi⟩⟩
  exact Finset.disjoint_left.mp hDisjoint (List.mem_toFinset.mpr hiIn) hiOld

private theorem disjoint_of_append {lo mid hi leftCount rightCount : ℕ}
    {left : DivisorBlock lo mid leftCount binarySmallDivisorRowCheck}
    {right : DivisorBlock mid hi rightCount binarySmallDivisorRowCheck}
    (hLo : lo ≤ mid) (hHi : mid ≤ hi)
    (hLeft : Disjoint extendedBinaryIndices left.indices.toFinset)
    (hRight : Disjoint extendedBinaryIndices right.indices.toFinset) :
    Disjoint extendedBinaryIndices (left.append right hLo hHi).indices.toFinset := by
  refine Finset.disjoint_left.mpr ?_
  intro i hiNew hiOld
  have hiOldList : i ∈ (left.rows ++ right.rows).map Prod.fst := List.mem_toFinset.mp hiOld
  rw [List.map_append] at hiOldList
  rcases List.mem_append.mp hiOldList with hiLeft | hiRight
  · exact Finset.disjoint_left.mp hLeft hiNew (List.mem_toFinset.mpr hiLeft)
  · exact Finset.disjoint_left.mp hRight hiNew (List.mem_toFinset.mpr hiRight)

private theorem checkBlock0 :
    checkDisjointIncreasing 571 (extendedIndicesIn 2503 8693)
      divisorRowsPart00.indices = true := by decide +kernel

private theorem disjointBlock0 : Disjoint extendedBinaryIndices divisorRowsPart00.indices.toFinset :=
  disjoint_of_interval_check divisorRowsPart00 checkBlock0

private theorem checkBlock1 :
    checkDisjointIncreasing 1196 (extendedIndicesIn 8693 23909)
      nearBinarySmallDivisorRowsLeftLeftRight.indices = true := by decide +kernel

private theorem disjointBlock1 : Disjoint extendedBinaryIndices nearBinarySmallDivisorRowsLeftLeftRight.indices.toFinset :=
  disjoint_of_interval_check nearBinarySmallDivisorRowsLeftLeftRight checkBlock1

private theorem checkBlock2 :
    checkDisjointIncreasing 621 (extendedIndicesIn 23909 32159)
      divisorRowsPart03.indices = true := by decide +kernel

private theorem disjointBlock2 : Disjoint extendedBinaryIndices divisorRowsPart03.indices.toFinset :=
  disjoint_of_interval_check divisorRowsPart03 checkBlock2

private theorem checkBlock3 :
    checkDisjointIncreasing 1252 (extendedIndicesIn 32159 49411)
      nearBinarySmallDivisorRowsLeftRightRight.indices = true := by decide +kernel

private theorem disjointBlock3 : Disjoint extendedBinaryIndices nearBinarySmallDivisorRowsLeftRightRight.indices.toFinset :=
  disjoint_of_interval_check nearBinarySmallDivisorRowsLeftRightRight checkBlock3

private theorem checkBlock4 :
    checkDisjointIncreasing 1799 (extendedIndicesIn 49411 75679)
      nearBinarySmallDivisorRowsRightLeft.indices = true := by decide +kernel

private theorem disjointBlock4 : Disjoint extendedBinaryIndices nearBinarySmallDivisorRowsRightLeft.indices.toFinset :=
  disjoint_of_interval_check nearBinarySmallDivisorRowsRightLeft checkBlock4

private theorem checkBlock5 :
    checkDisjointIncreasing 1224 (extendedIndicesIn 75679 95101)
      nearBinarySmallDivisorRowsRightRightLeft.indices = true := by decide +kernel

private theorem disjointBlock5 : Disjoint extendedBinaryIndices nearBinarySmallDivisorRowsRightRightLeft.indices.toFinset :=
  disjoint_of_interval_check nearBinarySmallDivisorRowsRightRightLeft checkBlock5

private theorem checkBlock6 :
    checkDisjointIncreasing 697 (extendedIndicesIn 95101 106836)
      nearBinarySmallDivisorRowsRightRightRight.indices = true := by decide +kernel

private theorem disjointBlock6 : Disjoint extendedBinaryIndices nearBinarySmallDivisorRowsRightRightRight.indices.toFinset :=
  disjoint_of_interval_check nearBinarySmallDivisorRowsRightRightRight checkBlock6

private theorem disjointLeftLeft :
    Disjoint extendedBinaryIndices nearBinarySmallDivisorRowsLeftLeft.indices.toFinset :=
  disjoint_of_append (left := divisorRowsPart00)
    (right := nearBinarySmallDivisorRowsLeftLeftRight) (by decide) (by decide)
    disjointBlock0 disjointBlock1

private theorem disjointLeftRight :
    Disjoint extendedBinaryIndices nearBinarySmallDivisorRowsLeftRight.indices.toFinset :=
  disjoint_of_append (left := divisorRowsPart03)
    (right := nearBinarySmallDivisorRowsLeftRightRight) (by decide) (by decide)
    disjointBlock2 disjointBlock3

private theorem disjointLeft :
    Disjoint extendedBinaryIndices nearBinarySmallDivisorRowsLeft.indices.toFinset :=
  disjoint_of_append (left := nearBinarySmallDivisorRowsLeftLeft)
    (right := nearBinarySmallDivisorRowsLeftRight) (by decide) (by decide)
    disjointLeftLeft disjointLeftRight

private theorem disjointRightRight :
    Disjoint extendedBinaryIndices nearBinarySmallDivisorRowsRightRight.indices.toFinset :=
  disjoint_of_append (left := nearBinarySmallDivisorRowsRightRightLeft)
    (right := nearBinarySmallDivisorRowsRightRightRight) (by decide) (by decide)
    disjointBlock5 disjointBlock6

private theorem disjointRight :
    Disjoint extendedBinaryIndices nearBinarySmallDivisorRowsRight.indices.toFinset :=
  disjoint_of_append (left := nearBinarySmallDivisorRowsRightLeft)
    (right := nearBinarySmallDivisorRowsRightRight) (by decide) (by decide)
    disjointBlock4 disjointRightRight

/-- The additional checked half-indices are disjoint from the earlier divisor table. -/
theorem extended_binary_indices_disjoint :
    Disjoint extendedBinaryIndices excludedNearBinaryHalfIndices.toFinset :=
  disjoint_of_append (left := nearBinarySmallDivisorRowsLeft)
    (right := nearBinarySmallDivisorRowsRight) (by decide) (by decide)
    disjointLeft disjointRight

#print axioms extended_binary_indices_disjoint

end OMA.Erdos1052Z11NineExtendedBinaryDivisorData
