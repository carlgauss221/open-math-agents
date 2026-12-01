import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b04_s03 :
    ((pairCoreTerminalBaseBlock4.drop 23).take 8).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b04_s03

theorem near_tail_checked_b04_s04 :
    ((pairCoreTerminalBaseBlock4.drop 31).take 9).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b04_s04

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
