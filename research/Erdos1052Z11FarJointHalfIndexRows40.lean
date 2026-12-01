import Erdos1052Z11FarJointHalfIndexProjectionData

namespace OMA.Erdos1052Z11FarJointHalfIndexCatalog

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 25000

theorem far_joint_row_block_40_checked :
    farJointRowBlock40.all farJointHalfIndexRowCheck = true := by
  decide +kernel

theorem far_joint_row_block_40_bounds :
    (farJointRowPairs farJointRowBlock40).all farJointPairBoundCheck = true := by
  decide +kernel

theorem far_joint_representative_block_40_checked :
    farJointRepresentativeBlock40.all
      (fun p => decide (p ∈ farJointRowPairs farJointRowBlock40)) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarJointHalfIndexCatalog
