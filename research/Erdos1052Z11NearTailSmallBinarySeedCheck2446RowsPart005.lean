import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b01_s00 :
    (pairCoreTerminalBaseBlock1.take 10).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b01_s00

theorem near_tail_checked_b01_s01 :
    ((pairCoreTerminalBaseBlock1.drop 10).take 14).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b01_s01

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
