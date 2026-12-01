import Erdos1052Z11FarTerminalMultiplierCoverage4009Kernel

namespace OMA.Erdos1052Z11FarTerminalMultiplierCoverage4009

set_option maxRecDepth 32000
set_option maxHeartbeats 28000000

theorem far_terminal_pair_slice_04_checked4009 :
    productCheckSlice farTerminalPairFactors4009 farTerminalPairProductCheck4009 24 15 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarTerminalMultiplierCoverage4009
