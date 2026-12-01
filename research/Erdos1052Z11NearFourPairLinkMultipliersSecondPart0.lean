import Erdos1052Z11NearFourPairLinkMultipliersSecondParts

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

theorem second_r_core_checked : secondRCoreCandidates.all secondRCheckPart = true := by decide +kernel
theorem second_r_block_0 : secondRBlockCheck 0 = true := by decide +kernel
theorem second_r_block_1 : secondRBlockCheck 1 = true := by decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
