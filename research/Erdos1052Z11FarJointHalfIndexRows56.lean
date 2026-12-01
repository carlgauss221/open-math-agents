import Erdos1052Z11FarJointHalfIndexProjectionData

namespace OMA.Erdos1052Z11FarJointHalfIndexCatalog

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 25000

theorem far_joint_row_block_56_checked :
    farJointRowBlock56.all farJointHalfIndexRowCheck = true := by
  decide +kernel

theorem far_joint_row_block_56_bounds :
    (farJointRowPairs farJointRowBlock56).all farJointPairBoundCheck = true := by
  decide +kernel

theorem far_joint_representative_block_56_checked :
    farJointRepresentativeBlock56.all
      (fun p => decide (p ∈ farJointRowPairs farJointRowBlock56)) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarJointHalfIndexCatalog
