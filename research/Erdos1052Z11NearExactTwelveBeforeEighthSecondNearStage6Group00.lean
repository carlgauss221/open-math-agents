import Erdos1052Z11NearExactTwelveBeforeEighthChecks

namespace OMA.Erdos1052Z11NearExactTwelveBeforeEighth

open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNear_stage6_group0 :
    (((beforeSixthList 57541523968855453 25364273089539473407).drop 0).take 48).all (sixthParentCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel

theorem secondNear_stage6_group1 :
    (((beforeSixthList 57541523968855453 25364273089539473407).drop 48).take 48).all (sixthParentCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveBeforeEighth
