import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b06_s02 :
    ((pairCoreTerminalBaseBlock6.drop 29).take 15).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b06_s02

theorem near_tail_checked_b06_s03 :
    ((pairCoreTerminalBaseBlock6.drop 44).take 16).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b06_s03

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
