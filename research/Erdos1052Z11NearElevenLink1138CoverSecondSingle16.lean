import Erdos1052Z11NearElevenLink1138RCoverageBase

namespace OMA.Erdos1052Z11NearElevenLink1138

set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

open OMA.Erdos1052Z11NearFourPairLinkChecks (NearLinkParts)

theorem secondSingleCover16 : elevenRSingleSlice 57541523968855453 131 13 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearElevenLink1138
