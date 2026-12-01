import Erdos1052Z11FarTerminalMultiplierCoverage4009Kernel

namespace OMA.Erdos1052Z11FarTerminalMultiplierCoverage4009

set_option maxRecDepth 32000
set_option maxHeartbeats 28000000

theorem far_terminal_prefix_slice_23_checked4009 :
    productCheckSlice farTerminalPrefixFactors4009 farTerminalPrefixProductCheck4009 47 24 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarTerminalMultiplierCoverage4009
