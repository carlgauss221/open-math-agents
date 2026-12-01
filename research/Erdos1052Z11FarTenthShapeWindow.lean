import Erdos1052Z11FarTenthShapeValidity1
import Erdos1052Z11FarTenthShapeValidity2
import Erdos1052Z11FarTenthShapeValidity3
import Erdos1052Z11FarTenthShapeValidity4
import Erdos1052Z11FarTenthShapeValidity5
import Erdos1052Z11FarTenthShapeValidity6
import Erdos1052Z11FarTenthShapeValidity7
import Erdos1052Z11FarTenthShapeValidity8

namespace OMA.Erdos1052Z11FarTenthShapeCatalog

set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

theorem far_tenth_shape_tree_valid :
    farTenthShapeTree.valid farTenthShapeFloor farTenthShapeLimit = true := by
  unfold farTenthShapeTree
  exact shape_tree_branch_valid (by rfl) (by decide) (by decide)
    (shape_tree_branch_valid (by rfl) (by decide) (by decide)
      (shape_tree_branch_valid (by rfl) (by decide) (by decide)
        (shape_tree_branch_valid (by rfl) (by decide) (by decide)
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_0_valid)
            (far_tenth_shape_data_block_1_valid))
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_2_valid)
            (far_tenth_shape_data_block_3_valid)))
        (shape_tree_branch_valid (by rfl) (by decide) (by decide)
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_4_valid)
            (far_tenth_shape_data_block_5_valid))
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_6_valid)
            (shape_tree_branch_valid (by rfl) (by decide) (by decide)
              (far_tenth_shape_data_block_7_valid)
              (far_tenth_shape_data_block_8_valid)))))
      (shape_tree_branch_valid (by rfl) (by decide) (by decide)
        (shape_tree_branch_valid (by rfl) (by decide) (by decide)
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_9_valid)
            (far_tenth_shape_data_block_10_valid))
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_11_valid)
            (far_tenth_shape_data_block_12_valid)))
        (shape_tree_branch_valid (by rfl) (by decide) (by decide)
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_13_valid)
            (far_tenth_shape_data_block_14_valid))
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_15_valid)
            (shape_tree_branch_valid (by rfl) (by decide) (by decide)
              (far_tenth_shape_data_block_16_valid)
              (far_tenth_shape_data_block_17_valid))))))
    (shape_tree_branch_valid (by rfl) (by decide) (by decide)
      (shape_tree_branch_valid (by rfl) (by decide) (by decide)
        (shape_tree_branch_valid (by rfl) (by decide) (by decide)
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_18_valid)
            (far_tenth_shape_data_block_19_valid))
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_20_valid)
            (far_tenth_shape_data_block_21_valid)))
        (shape_tree_branch_valid (by rfl) (by decide) (by decide)
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_22_valid)
            (far_tenth_shape_data_block_23_valid))
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_24_valid)
            (shape_tree_branch_valid (by rfl) (by decide) (by decide)
              (far_tenth_shape_data_block_25_valid)
              (far_tenth_shape_data_block_26_valid)))))
      (shape_tree_branch_valid (by rfl) (by decide) (by decide)
        (shape_tree_branch_valid (by rfl) (by decide) (by decide)
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_27_valid)
            (far_tenth_shape_data_block_28_valid))
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_29_valid)
            (shape_tree_branch_valid (by rfl) (by decide) (by decide)
              (far_tenth_shape_data_block_30_valid)
              (far_tenth_shape_data_block_31_valid))))
        (shape_tree_branch_valid (by rfl) (by decide) (by decide)
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_32_valid)
            (far_tenth_shape_data_block_33_valid))
          (shape_tree_branch_valid (by rfl) (by decide) (by decide)
            (far_tenth_shape_data_block_34_valid)
            (shape_tree_branch_valid (by rfl) (by decide) (by decide)
              (far_tenth_shape_data_block_35_valid)
              (far_tenth_shape_data_block_36_valid))))))

theorem far_tenth_shape_window_empty_sound {lo hi x : ℕ}
    (hCheck : farTenthShapeWindowEmpty lo hi = true) (hMem : x ∈ farTenthShapeList)
    (hLo : lo ≤ x) (hHi : x ≤ hi) : False := by
  have hOrder := Nat.le_trans hLo hHi
  exact shape_window_empty_sound far_tenth_shape_tree_valid
    (by simpa only [farTenthShapeWindowEmpty, if_neg (Nat.not_lt_of_ge hOrder)] using hCheck) hMem hLo hHi

#print axioms far_tenth_shape_window_empty_sound

end OMA.Erdos1052Z11FarTenthShapeCatalog
