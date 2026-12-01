import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b09_s01 :
    ((pairCoreTerminalBaseBlock9.drop 28).take 29).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b09_s01

theorem near_tail_checked_b09_s02 :
    ((pairCoreTerminalBaseBlock9.drop 57).take 31).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b09_s02

theorem near_tail_checked_b09_s03 :
    (pairCoreTerminalBaseBlock9.drop 88).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b09_s03

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
