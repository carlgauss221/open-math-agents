import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b11_s01 :
    ((pairCoreTerminalBaseBlock11.drop 39).take 41).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b11_s01

theorem near_tail_checked_b11_s02 :
    (pairCoreTerminalBaseBlock11.drop 80).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b11_s02

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
