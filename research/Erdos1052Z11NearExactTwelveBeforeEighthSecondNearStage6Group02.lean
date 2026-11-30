import Erdos1052Z11NearExactTwelveBeforeEighthChecks

namespace OMA.Erdos1052Z11NearExactTwelveBeforeEighth

open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNear_stage6_group4 :
    (((beforeSixthList 57541523968855453 25364273089539473407).drop 192).take 48).all (sixthParentCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel

theorem secondNear_stage6_group5 :
    (((beforeSixthList 57541523968855453 25364273089539473407).drop 240).take 48).all (sixthParentCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveBeforeEighth
