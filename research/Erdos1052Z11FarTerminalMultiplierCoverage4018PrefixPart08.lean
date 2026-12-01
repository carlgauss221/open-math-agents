import Erdos1052Z11FarTerminalMultiplierCoverage4018Kernel

namespace OMA.Erdos1052Z11FarTerminalMultiplierCoverage4018

set_option maxRecDepth 32000
set_option maxHeartbeats 28000000

theorem far_terminal_prefix_slice_08_checked4018 : farTerminalPrefixProductSlice4018 8 1 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarTerminalMultiplierCoverage4018
