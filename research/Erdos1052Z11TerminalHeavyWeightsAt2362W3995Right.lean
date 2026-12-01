import Erdos1052Z11TerminalHeavyWeightsAt2362Kernel

namespace OMA.Erdos1052Z11TerminalHeavyWeightsAt2362

open OMA.Erdos1052Z11FarTerminalHeavySupportDataAt2362 (farTerminalHeavyMultiplierList)

set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 7000

theorem heavy_terminal_checked_3995_right : heavyTerminalWeightCheck 3995 (farTerminalHeavyMultiplierList.drop 119) = true := by
  decide +kernel

#print axioms heavy_terminal_checked_3995_right

end OMA.Erdos1052Z11TerminalHeavyWeightsAt2362
