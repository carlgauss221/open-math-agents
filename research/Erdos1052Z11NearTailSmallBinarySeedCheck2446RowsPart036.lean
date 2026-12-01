import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b53_s01 :
    (pairCoreTerminalBaseBlock53.drop 169).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b53_s01

theorem near_tail_checked_b54_s00 :
    pairCoreTerminalBaseBlock54.all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b54_s00

theorem near_tail_checked_b55_s00 :
    pairCoreTerminalBaseBlock55.all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b55_s00

theorem near_tail_checked_b56_s00 :
    pairCoreTerminalBaseBlock56.all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b56_s00

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
