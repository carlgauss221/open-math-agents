import Erdos1052Z11NearExactTwelveBeforeEighthChecks

namespace OMA.Erdos1052Z11NearExactTwelveBeforeEighth

open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNear_stage7_group2 :
    (((seventhParentRows 57541523968855453 25364273089539473407).drop 11).take 24).all (seventhParentCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel

theorem secondNear_stage7_group3 :
    (((seventhParentRows 57541523968855453 25364273089539473407).drop 35).take 10).all (seventhParentCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveBeforeEighth
