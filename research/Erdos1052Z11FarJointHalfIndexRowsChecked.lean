import Erdos1052Z11FarJointHalfIndexRows00
import Erdos1052Z11FarJointHalfIndexRows08
import Erdos1052Z11FarJointHalfIndexRows16
import Erdos1052Z11FarJointHalfIndexRows24
import Erdos1052Z11FarJointHalfIndexRows32
import Erdos1052Z11FarJointHalfIndexRows40
import Erdos1052Z11FarJointHalfIndexRows48
import Erdos1052Z11FarJointHalfIndexRows56
import Erdos1052Z11FarJointHalfIndexRows64

namespace OMA.Erdos1052Z11FarJointHalfIndexCatalog

private theorem append_checked {xs ys : List (ℕ × ℕ)}
    (hx : xs.all farJointPairBoundCheck = true) (hy : ys.all farJointPairBoundCheck = true) :
    (xs ++ ys).all farJointPairBoundCheck = true := by
  simp only [List.all_append, hx, hy, Bool.and_self]

private theorem subset_of_check {xs ys : List (ℕ × ℕ)}
    (h : xs.all (fun p => decide (p ∈ ys)) = true) : xs ⊆ ys := by
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem append_subsets {xs ys lhs rhs : List (ℕ × ℕ)}
    (hx : xs ⊆ lhs) (hy : ys ⊆ rhs) : xs ++ ys ⊆ lhs ++ rhs := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact List.mem_append.mpr (Or.inl (hx hp))
  · exact List.mem_append.mpr (Or.inr (hy hp))

theorem far_joint_half_index_rows_checked :
    farJointHalfIndexRows.all farJointHalfIndexRowCheck = true := by
  simp only [farJointHalfIndexRows, List.all_append,
    far_joint_row_block_00_checked, far_joint_row_block_08_checked, far_joint_row_block_16_checked,
    far_joint_row_block_24_checked, far_joint_row_block_32_checked, far_joint_row_block_40_checked,
    far_joint_row_block_48_checked, far_joint_row_block_56_checked, far_joint_row_block_64_checked, Bool.and_self]

theorem far_joint_pair_bounds_checked :
    farJointHalfIndexPairs.all farJointPairBoundCheck = true := by
  simp only [farJointHalfIndexPairs, farJointHalfIndexRows, List.flatMap_append]
  exact append_checked
    (append_checked
    (append_checked
    (append_checked
    (append_checked
    (append_checked
    (append_checked
    (append_checked
    (far_joint_row_block_00_bounds)
    (far_joint_row_block_08_bounds))
    (far_joint_row_block_16_bounds))
    (far_joint_row_block_24_bounds))
    (far_joint_row_block_32_bounds))
    (far_joint_row_block_40_bounds))
    (far_joint_row_block_48_bounds))
    (far_joint_row_block_56_bounds))
    (far_joint_row_block_64_bounds)

theorem far_joint_binary_representative_pairs_subset :
    farJointBinaryRepresentativePairs ⊆ farJointHalfIndexPairs := by
  simp only [farJointBinaryRepresentativePairs, farJointHalfIndexPairs,
    farJointHalfIndexRows, List.flatMap_append]
  exact append_subsets
    (append_subsets
    (append_subsets
    (append_subsets
    (append_subsets
    (append_subsets
    (append_subsets
    (append_subsets
    (subset_of_check far_joint_representative_block_00_checked)
    (subset_of_check far_joint_representative_block_08_checked))
    (subset_of_check far_joint_representative_block_16_checked))
    (subset_of_check far_joint_representative_block_24_checked))
    (subset_of_check far_joint_representative_block_32_checked))
    (subset_of_check far_joint_representative_block_40_checked))
    (subset_of_check far_joint_representative_block_48_checked))
    (subset_of_check far_joint_representative_block_56_checked))
    (subset_of_check far_joint_representative_block_64_checked)

end OMA.Erdos1052Z11FarJointHalfIndexCatalog
