import Erdos1052Z11NearTailSmallBinarySeedCheck2446Tables

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem near_tail_checked_b21_s00 :
    pairCoreTerminalBaseBlock21.all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b21_s00

theorem near_tail_checked_b22_s00 :
    pairCoreTerminalBaseBlock22.all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b22_s00

theorem near_tail_checked_b23_s00 :
    pairCoreTerminalBaseBlock23.all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b23_s00

theorem near_tail_checked_b24_s00 :
    pairCoreTerminalBaseBlock24.all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b24_s00

theorem near_tail_checked_b25_s00 :
    pairCoreTerminalBaseBlock25.all nearTailCheckBoth2446 = true := by
  decide +kernel

#print axioms near_tail_checked_b25_s00

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
