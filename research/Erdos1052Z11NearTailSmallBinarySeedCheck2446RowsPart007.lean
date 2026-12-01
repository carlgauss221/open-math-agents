import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b02_s00 :
    (pairCoreTerminalBaseBlock2.take 68).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b02_s00

theorem near_tail_checked_b02_s01 :
    (pairCoreTerminalBaseBlock2.drop 68).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b02_s01

theorem near_tail_checked_b03_s00 :
    pairCoreTerminalBaseBlock3.all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b03_s00

theorem near_tail_checked_b04_s00 :
    (pairCoreTerminalBaseBlock4.take 7).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b04_s00

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
