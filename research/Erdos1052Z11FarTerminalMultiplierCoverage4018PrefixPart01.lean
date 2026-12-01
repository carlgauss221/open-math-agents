import Erdos1052Z11FarTerminalMultiplierCoverage4018Kernel

namespace OMA.Erdos1052Z11FarTerminalMultiplierCoverage4018

set_option maxRecDepth 32000
set_option maxHeartbeats 28000000

theorem far_terminal_prefix_slice_01_checked4018 : farTerminalPrefixProductSlice4018 1 1 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarTerminalMultiplierCoverage4018
