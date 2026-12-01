import Erdos1052Z11SingleNonseedJointResidueBands

namespace OMA.Erdos1052Z11SingleNonseedJointResidueCases

set_option exponentiation.threshold 10000
set_option maxRecDepth 22000
set_option maxHeartbeats 14000000

theorem eleven_power_checks_late : elevenPowerResidueCheck (elevenExponents.drop 9) = true := by
  decide +kernel

theorem sophie_residue_checks_late : sophieResidueCheck (sophieBinaryIndices.drop 63) = true := by
  decide +kernel

theorem joint_residue_band_checks_late : jointResidueBandCheck (elevenExponents.drop 9) = true := by
  decide +kernel

end OMA.Erdos1052Z11SingleNonseedJointResidueCases
