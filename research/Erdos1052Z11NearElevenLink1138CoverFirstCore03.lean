import Erdos1052Z11NearElevenLink1138RCoverageFast

namespace OMA.Erdos1052Z11NearElevenLink1138

set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

open OMA.Erdos1052Z11NearFourPairLinkChecks (NearLinkParts)

theorem firstCoreCover03 : elevenRCoreSlice 57541523965341613 586 105 = true := by
  exact eleven_r_core_slice_of_fast (by decide +kernel)

end OMA.Erdos1052Z11NearElevenLink1138
