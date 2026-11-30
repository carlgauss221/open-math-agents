import Erdos1052Z11NearExactTwelveBeforeEighthChecks

namespace OMA.Erdos1052Z11NearExactTwelveBeforeEighth

open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstFarther_stage6_group6 :
    (((beforeSixthList 57541523965341613 40509232342592651263).drop 288).take 48).all (sixthParentCheck 57541523965341613 40509232342592651263) = true := by
  decide +kernel

theorem firstFarther_stage6_group7 :
    (((beforeSixthList 57541523965341613 40509232342592651263).drop 336).take 11).all (sixthParentCheck 57541523965341613 40509232342592651263) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveBeforeEighth
