import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b17_s00 :
    (pairCoreTerminalBaseBlock17.take 112).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b17_s00

theorem near_tail_checked_b17_s01 :
    (pairCoreTerminalBaseBlock17.drop 112).all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b17_s01

theorem near_tail_checked_b18_s00 :
    pairCoreTerminalBaseBlock18.all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b18_s00

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
