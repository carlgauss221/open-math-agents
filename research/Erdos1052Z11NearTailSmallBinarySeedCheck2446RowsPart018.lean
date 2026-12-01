import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b07_s03 :
    ((pairCoreTerminalBaseBlock7.drop 57).take 21).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b07_s03

theorem near_tail_checked_b07_s04 :
    (pairCoreTerminalBaseBlock7.drop 78).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b07_s04

theorem near_tail_checked_b08_s00 :
    (pairCoreTerminalBaseBlock8.take 22).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b08_s00

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
