import Erdos1052Z11SortedIndexDisjoint
import Erdos1052Z11NineExtendedElevenDivisorData
import Erdos1052Z11NearNineElevenSmallDivisorExclusions
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineExtendedElevenDivisorData

open OMA.Erdos1052Z11SortedIndexDisjoint
  (checkDisjointIncreasing disjoint_toFinset_of_check)
open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearElevenSmallDivisorData
open OMA.Erdos1052Z11NearNineElevenSmallDivisorExclusions (excludedNearElevenHalfIndices)

open private nearElevenSmallDivisorRowsLeftLeftLeft
  nearElevenSmallDivisorRowsLeftLeftRight
  nearElevenSmallDivisorRowsLeftLeft
  nearElevenSmallDivisorRowsLeftRightLeft
  nearElevenSmallDivisorRowsLeftRightRight
  nearElevenSmallDivisorRowsLeftRight
  nearElevenSmallDivisorRowsLeft
  nearElevenSmallDivisorRowsRightLeftLeft
  nearElevenSmallDivisorRowsRightLeftRight
  nearElevenSmallDivisorRowsRightLeft
  nearElevenSmallDivisorRowsRightRightLeft
  nearElevenSmallDivisorRowsRightRightRightRight
  nearElevenSmallDivisorRowsRightRightRight
  nearElevenSmallDivisorRowsRightRight
  nearElevenSmallDivisorRowsRight
  from Erdos1052Z11NearElevenSmallDivisorData

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000

private def extendedIndicesIn (lo hi : ℕ) : List ℕ :=
  extendedElevenRows.indices.filter (fun i => decide (lo ≤ i ∧ i < hi))

private theorem disjoint_of_interval_check {lo hi count fuel : ℕ}
    (block : DivisorBlock lo hi count)
    (hCheck : checkDisjointIncreasing fuel (extendedIndicesIn lo hi) block.indices = true) :
    Disjoint extendedElevenIndices block.indices.toFinset := by
  have hNew : extendedElevenRows.indices.Pairwise (· < ·) :=
    List.pairwise_map.mpr extendedElevenRows.ordered
  have hNewIn : (extendedIndicesIn lo hi).Pairwise (· < ·) :=
    hNew.filter (fun i => decide (lo ≤ i ∧ i < hi))
  have hOld : block.indices.Pairwise (· < ·) := List.pairwise_map.mpr block.ordered
  have hDisjoint := disjoint_toFinset_of_check hNewIn hOld hCheck
  refine Finset.disjoint_left.mpr ?_
  intro i hiNew hiOld
  have hiOldList : i ∈ block.rows.map Prod.fst := List.mem_toFinset.mp hiOld
  obtain ⟨row, hRow, hEq⟩ := List.mem_map.mp hiOldList
  subst i
  obtain ⟨hLo, hHi, _⟩ := block.checked row hRow
  have hiIn : row.1 ∈ extendedIndicesIn lo hi :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hiNew, decide_eq_true ⟨hLo,hHi⟩⟩
  exact Finset.disjoint_left.mp hDisjoint (List.mem_toFinset.mpr hiIn) hiOld

private theorem disjoint_of_append {lo mid hi leftCount rightCount : ℕ}
    {left : DivisorBlock lo mid leftCount}
    {right : DivisorBlock mid hi rightCount}
    (hLo : lo ≤ mid) (hHi : mid ≤ hi)
    (hLeft : Disjoint extendedElevenIndices left.indices.toFinset)
    (hRight : Disjoint extendedElevenIndices right.indices.toFinset) :
    Disjoint extendedElevenIndices (left.append right hLo hHi).indices.toFinset := by
  refine Finset.disjoint_left.mpr ?_
  intro i hiNew hiOld
  have hiOldList : i ∈ (left.rows ++ right.rows).map Prod.fst := List.mem_toFinset.mp hiOld
  rw [List.map_append] at hiOldList
  rcases List.mem_append.mp hiOldList with hiLeft | hiRight
  · exact Finset.disjoint_left.mp hLeft hiNew (List.mem_toFinset.mpr hiLeft)
  · exact Finset.disjoint_left.mp hRight hiNew (List.mem_toFinset.mpr hiRight)

private theorem checkBlock0Left :
    checkDisjointIncreasing 679 (extendedIndicesIn 191 9533)
      divisorRowsPart00.indices = true := by decide +kernel

private theorem checkBlock0Right :
    checkDisjointIncreasing 668 (extendedIndicesIn 9533 21247)
      divisorRowsPart01.indices = true := by decide +kernel

private theorem disjointBlock0 :
    Disjoint extendedElevenIndices nearElevenSmallDivisorRowsLeftLeftLeft.indices.toFinset :=
  disjoint_of_append (left := divisorRowsPart00) (right := divisorRowsPart01) (by decide) (by decide)
    (disjoint_of_interval_check divisorRowsPart00 checkBlock0Left)
    (disjoint_of_interval_check divisorRowsPart01 checkBlock0Right)

private theorem checkBlock1Left :
    checkDisjointIncreasing 647 (extendedIndicesIn 21247 33331)
      divisorRowsPart02.indices = true := by decide +kernel

private theorem checkBlock1Right :
    checkDisjointIncreasing 677 (extendedIndicesIn 33331 47497)
      divisorRowsPart03.indices = true := by decide +kernel

private theorem disjointBlock1 :
    Disjoint extendedElevenIndices nearElevenSmallDivisorRowsLeftLeftRight.indices.toFinset :=
  disjoint_of_append (left := divisorRowsPart02) (right := divisorRowsPart03) (by decide) (by decide)
    (disjoint_of_interval_check divisorRowsPart02 checkBlock1Left)
    (disjoint_of_interval_check divisorRowsPart03 checkBlock1Right)

private theorem checkBlock2 :
    checkDisjointIncreasing 1327 (extendedIndicesIn 47497 76679)
      nearElevenSmallDivisorRowsLeftRightLeft.indices = true := by decide +kernel

private theorem disjointBlock2 : Disjoint extendedElevenIndices nearElevenSmallDivisorRowsLeftRightLeft.indices.toFinset :=
  disjoint_of_interval_check nearElevenSmallDivisorRowsLeftRightLeft checkBlock2

private theorem checkBlock3Left :
    checkDisjointIncreasing 673 (extendedIndicesIn 76679 91837)
      divisorRowsPart06.indices = true := by decide +kernel

private theorem checkBlock3Right :
    checkDisjointIncreasing 671 (extendedIndicesIn 91837 107273)
      divisorRowsPart07.indices = true := by decide +kernel

private theorem disjointBlock3 :
    Disjoint extendedElevenIndices nearElevenSmallDivisorRowsLeftRightRight.indices.toFinset :=
  disjoint_of_append (left := divisorRowsPart06) (right := divisorRowsPart07) (by decide) (by decide)
    (disjoint_of_interval_check divisorRowsPart06 checkBlock3Left)
    (disjoint_of_interval_check divisorRowsPart07 checkBlock3Right)

private theorem checkBlock4 :
    checkDisjointIncreasing 1371 (extendedIndicesIn 107273 138977)
      nearElevenSmallDivisorRowsRightLeftLeft.indices = true := by decide +kernel

private theorem disjointBlock4 : Disjoint extendedElevenIndices nearElevenSmallDivisorRowsRightLeftLeft.indices.toFinset :=
  disjoint_of_interval_check nearElevenSmallDivisorRowsRightLeftLeft checkBlock4

private theorem checkBlock5Left :
    checkDisjointIncreasing 687 (extendedIndicesIn 138977 156671)
      divisorRowsPart10.indices = true := by decide +kernel

private theorem checkBlock5Right :
    checkDisjointIncreasing 669 (extendedIndicesIn 156671 173561)
      divisorRowsPart11.indices = true := by decide +kernel

private theorem disjointBlock5 :
    Disjoint extendedElevenIndices nearElevenSmallDivisorRowsRightLeftRight.indices.toFinset :=
  disjoint_of_append (left := divisorRowsPart10) (right := divisorRowsPart11) (by decide) (by decide)
    (disjoint_of_interval_check divisorRowsPart10 checkBlock5Left)
    (disjoint_of_interval_check divisorRowsPart11 checkBlock5Right)

private theorem checkBlock6 :
    checkDisjointIncreasing 1356 (extendedIndicesIn 173561 206953)
      nearElevenSmallDivisorRowsRightRightLeft.indices = true := by decide +kernel

private theorem disjointBlock6 : Disjoint extendedElevenIndices nearElevenSmallDivisorRowsRightRightLeft.indices.toFinset :=
  disjoint_of_interval_check nearElevenSmallDivisorRowsRightRightLeft checkBlock6

private theorem checkBlock7 :
    checkDisjointIncreasing 660 (extendedIndicesIn 206953 224863)
      divisorRowsPart14.indices = true := by decide +kernel

private theorem disjointBlock7 : Disjoint extendedElevenIndices divisorRowsPart14.indices.toFinset :=
  disjoint_of_interval_check divisorRowsPart14 checkBlock7

private theorem checkBlock8 :
    checkDisjointIncreasing 829 (extendedIndicesIn 224863 245818)
      nearElevenSmallDivisorRowsRightRightRightRight.indices = true := by decide +kernel

private theorem disjointBlock8 : Disjoint extendedElevenIndices nearElevenSmallDivisorRowsRightRightRightRight.indices.toFinset :=
  disjoint_of_interval_check nearElevenSmallDivisorRowsRightRightRightRight checkBlock8

private theorem disjointLeftLeft :
    Disjoint extendedElevenIndices nearElevenSmallDivisorRowsLeftLeft.indices.toFinset :=
  disjoint_of_append (left := nearElevenSmallDivisorRowsLeftLeftLeft)
    (right := nearElevenSmallDivisorRowsLeftLeftRight) (by decide) (by decide)
    disjointBlock0 disjointBlock1

private theorem disjointLeftRight :
    Disjoint extendedElevenIndices nearElevenSmallDivisorRowsLeftRight.indices.toFinset :=
  disjoint_of_append (left := nearElevenSmallDivisorRowsLeftRightLeft)
    (right := nearElevenSmallDivisorRowsLeftRightRight) (by decide) (by decide)
    disjointBlock2 disjointBlock3

private theorem disjointLeft :
    Disjoint extendedElevenIndices nearElevenSmallDivisorRowsLeft.indices.toFinset :=
  disjoint_of_append (left := nearElevenSmallDivisorRowsLeftLeft)
    (right := nearElevenSmallDivisorRowsLeftRight) (by decide) (by decide)
    disjointLeftLeft disjointLeftRight

private theorem disjointRightLeft :
    Disjoint extendedElevenIndices nearElevenSmallDivisorRowsRightLeft.indices.toFinset :=
  disjoint_of_append (left := nearElevenSmallDivisorRowsRightLeftLeft)
    (right := nearElevenSmallDivisorRowsRightLeftRight) (by decide) (by decide)
    disjointBlock4 disjointBlock5

private theorem disjointRightRightRight :
    Disjoint extendedElevenIndices nearElevenSmallDivisorRowsRightRightRight.indices.toFinset :=
  disjoint_of_append (left := divisorRowsPart14)
    (right := nearElevenSmallDivisorRowsRightRightRightRight) (by decide) (by decide)
    disjointBlock7 disjointBlock8

private theorem disjointRightRight :
    Disjoint extendedElevenIndices nearElevenSmallDivisorRowsRightRight.indices.toFinset :=
  disjoint_of_append (left := nearElevenSmallDivisorRowsRightRightLeft)
    (right := nearElevenSmallDivisorRowsRightRightRight) (by decide) (by decide)
    disjointBlock6 disjointRightRightRight

private theorem disjointRight :
    Disjoint extendedElevenIndices nearElevenSmallDivisorRowsRight.indices.toFinset :=
  disjoint_of_append (left := nearElevenSmallDivisorRowsRightLeft)
    (right := nearElevenSmallDivisorRowsRightRight) (by decide) (by decide)
    disjointRightLeft disjointRightRight

/-- The additional checked half-indices are disjoint from the earlier divisor table. -/
theorem extended_eleven_indices_disjoint :
    Disjoint extendedElevenIndices excludedNearElevenHalfIndices.toFinset :=
  disjoint_of_append (left := nearElevenSmallDivisorRowsLeft)
    (right := nearElevenSmallDivisorRowsRight) (by decide) (by decide)
    disjointLeft disjointRight

#print axioms extended_eleven_indices_disjoint

end OMA.Erdos1052Z11NineExtendedElevenDivisorData
