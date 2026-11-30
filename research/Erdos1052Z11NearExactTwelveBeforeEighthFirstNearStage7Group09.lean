import Erdos1052Z11NearExactTwelveBeforeEighthChecks

namespace OMA.Erdos1052Z11NearExactTwelveBeforeEighth

open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstNear_stage7_group18 :
    (((seventhParentRows 57541523965341613 25364273089539473407).drop 314).take 19).all (seventhParentCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem firstNear_stage7_group19 :
    (((seventhParentRows 57541523965341613 25364273089539473407).drop 333).take 21).all (seventhParentCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveBeforeEighth
