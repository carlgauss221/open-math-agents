import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b00_s07 :
    ((pairCoreTerminalBaseBlock0.drop 19).take 6).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b00_s07

theorem near_tail_checked_b00_s08 :
    ((pairCoreTerminalBaseBlock0.drop 25).take 6).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b00_s08

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
