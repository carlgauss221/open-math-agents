import Erdos1052Z11NearExactTwelveBeforeEighthChecks

namespace OMA.Erdos1052Z11NearExactTwelveBeforeEighth

open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondFarther_stage7_group12 :
    (((seventhParentRows 57541523968855453 40509232342592651263).drop 193).take 15).all (seventhParentCheck 57541523968855453 40509232342592651263) = true := by
  decide +kernel

theorem secondFarther_stage7_group13 :
    (((seventhParentRows 57541523968855453 40509232342592651263).drop 208).take 14).all (seventhParentCheck 57541523968855453 40509232342592651263) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveBeforeEighth
