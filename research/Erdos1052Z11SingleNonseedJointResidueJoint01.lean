import Erdos1052Z11SingleNonseedJointResidueChecks

namespace OMA.Erdos1052Z11SingleNonseedJointResidueCases

set_option exponentiation.threshold 10000
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000

theorem joint_residue_slice_01 : jointResidueCheck ((elevenExponents.drop 3).take 3) = true := by
  decide +kernel

end OMA.Erdos1052Z11SingleNonseedJointResidueCases
