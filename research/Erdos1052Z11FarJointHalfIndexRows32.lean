import Erdos1052Z11FarJointHalfIndexProjectionData

namespace OMA.Erdos1052Z11FarJointHalfIndexCatalog

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 25000

theorem far_joint_row_block_32_checked :
    farJointRowBlock32.all farJointHalfIndexRowCheck = true := by
  decide +kernel

theorem far_joint_row_block_32_bounds :
    (farJointRowPairs farJointRowBlock32).all farJointPairBoundCheck = true := by
  decide +kernel

theorem far_joint_representative_block_32_checked :
    farJointRepresentativeBlock32.all
      (fun p => decide (p ∈ farJointRowPairs farJointRowBlock32)) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarJointHalfIndexCatalog
