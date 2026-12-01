import Erdos1052Z11NearElevenLink1138RCoverageFast

namespace OMA.Erdos1052Z11NearElevenLink1138

set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

open OMA.Erdos1052Z11NearFourPairLinkChecks (NearLinkParts)

theorem secondSingleCover14 : elevenRSingleSlice 57541523968855453 108 11 = true := by
  exact eleven_r_single_slice_of_fast (by decide +kernel)

end OMA.Erdos1052Z11NearElevenLink1138
