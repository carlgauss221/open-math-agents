import Erdos1052Z11NearExactTwelveBeforeEighthChecks

namespace OMA.Erdos1052Z11NearExactTwelveBeforeEighth

open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstFarther_stage7_group22 :
    (((seventhParentRows 57541523965341613 40509232342592651263).drop 417).take 29).all (seventhParentCheck 57541523965341613 40509232342592651263) = true := by
  decide +kernel

theorem firstFarther_stage7_group23 :
    (((seventhParentRows 57541523965341613 40509232342592651263).drop 446).take 28).all (seventhParentCheck 57541523965341613 40509232342592651263) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveBeforeEighth
