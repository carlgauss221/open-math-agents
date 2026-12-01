import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b07_s01 :
    ((pairCoreTerminalBaseBlock7.drop 18).take 19).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b07_s01

theorem near_tail_checked_b07_s02 :
    ((pairCoreTerminalBaseBlock7.drop 37).take 20).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b07_s02

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
