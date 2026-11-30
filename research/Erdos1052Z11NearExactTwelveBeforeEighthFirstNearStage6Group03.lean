import Erdos1052Z11NearExactTwelveBeforeEighthChecks

namespace OMA.Erdos1052Z11NearExactTwelveBeforeEighth

open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstNear_stage6_group6 :
    (((beforeSixthList 57541523965341613 25364273089539473407).drop 288).take 48).all (sixthParentCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem firstNear_stage6_group7 :
    (((beforeSixthList 57541523965341613 25364273089539473407).drop 336).take 17).all (sixthParentCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveBeforeEighth
