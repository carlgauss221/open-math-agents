import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b00_s09 :
    ((pairCoreTerminalBaseBlock0.drop 31).take 7).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b00_s09

theorem near_tail_checked_b00_s10 :
    ((pairCoreTerminalBaseBlock0.drop 38).take 8).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b00_s10

theorem near_tail_checked_b00_s11 :
    (pairCoreTerminalBaseBlock0.drop 46).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b00_s11

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
