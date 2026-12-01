import Erdos1052Z11FarJointHalfIndexProjectionData

namespace OMA.Erdos1052Z11FarJointHalfIndexCatalog

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 25000

theorem far_joint_row_block_64_checked :
    farJointRowBlock64.all farJointHalfIndexRowCheck = true := by
  decide +kernel

theorem far_joint_row_block_64_bounds :
    (farJointRowPairs farJointRowBlock64).all farJointPairBoundCheck = true := by
  decide +kernel

theorem far_joint_representative_block_64_checked :
    farJointRepresentativeBlock64.all
      (fun p => decide (p ∈ farJointRowPairs farJointRowBlock64)) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarJointHalfIndexCatalog
