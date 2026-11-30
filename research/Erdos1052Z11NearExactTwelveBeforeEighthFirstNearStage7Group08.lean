import Erdos1052Z11NearExactTwelveBeforeEighthChecks

namespace OMA.Erdos1052Z11NearExactTwelveBeforeEighth

open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstNear_stage7_group16 :
    (((seventhParentRows 57541523965341613 25364273089539473407).drop 267).take 23).all (seventhParentCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem firstNear_stage7_group17 :
    (((seventhParentRows 57541523965341613 25364273089539473407).drop 290).take 24).all (seventhParentCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveBeforeEighth
