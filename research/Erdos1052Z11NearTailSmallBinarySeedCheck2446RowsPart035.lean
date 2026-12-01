import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b52_s00 :
    (pairCoreTerminalBaseBlock52.take 152).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b52_s00

theorem near_tail_checked_b52_s01 :
    (pairCoreTerminalBaseBlock52.drop 152).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b52_s01

theorem near_tail_checked_b53_s00 :
    (pairCoreTerminalBaseBlock53.take 169).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b53_s00

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
