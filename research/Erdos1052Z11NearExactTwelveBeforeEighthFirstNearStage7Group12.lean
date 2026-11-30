import Erdos1052Z11NearExactTwelveBeforeEighthChecks

namespace OMA.Erdos1052Z11NearExactTwelveBeforeEighth

open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstNear_stage7_group24 :
    (((seventhParentRows 57541523965341613 25364273089539473407).drop 463).take 30).all (seventhParentCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem firstNear_stage7_group25 :
    (((seventhParentRows 57541523965341613 25364273089539473407).drop 493).take 39).all (seventhParentCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveBeforeEighth
