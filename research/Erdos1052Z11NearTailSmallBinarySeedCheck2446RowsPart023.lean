import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b10_s02 :
    ((pairCoreTerminalBaseBlock10.drop 66).take 36).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b10_s02

theorem near_tail_checked_b10_s03 :
    (pairCoreTerminalBaseBlock10.drop 102).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b10_s03

theorem near_tail_checked_b11_s00 :
    (pairCoreTerminalBaseBlock11.take 39).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b11_s00

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
