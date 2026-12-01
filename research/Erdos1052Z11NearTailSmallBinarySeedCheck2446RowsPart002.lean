import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b00_s05 :
    ((pairCoreTerminalBaseBlock0.drop 10).take 4).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b00_s05

theorem near_tail_checked_b00_s06 :
    ((pairCoreTerminalBaseBlock0.drop 14).take 5).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b00_s06

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
