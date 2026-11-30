import Erdos1052Z11NearExactTwelveBeforeEighthChecks

namespace OMA.Erdos1052Z11NearExactTwelveBeforeEighth

open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondFarther_stage7_group14 :
    (((seventhParentRows 57541523968855453 40509232342592651263).drop 222).take 14).all (seventhParentCheck 57541523968855453 40509232342592651263) = true := by
  decide +kernel

theorem secondFarther_stage7_group15 :
    (((seventhParentRows 57541523968855453 40509232342592651263).drop 236).take 13).all (seventhParentCheck 57541523968855453 40509232342592651263) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveBeforeEighth
