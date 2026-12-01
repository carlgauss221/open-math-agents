import Erdos1052Z11NearFourPairLinkMultipliersSecondParts

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

theorem second_r_block_2 : secondRBlockCheck 2 = true := by decide +kernel
theorem second_r_block_3 : secondRBlockCheck 3 = true := by decide +kernel

end OMA.Erdos1052Z11NearFourPairLinkChecks
