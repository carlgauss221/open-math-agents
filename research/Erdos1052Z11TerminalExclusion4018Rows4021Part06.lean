import Erdos1052Z11TerminalExclusion4018Kernel

namespace OMA.Erdos1052Z11TerminalExclusion4018

open OMA.Erdos1052Z11FarTerminalMultiplierData4018 (farTerminalMultiplierTree4018)

set_option maxRecDepth 36000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 7000

theorem terminal_window_checked_4021_part06 : terminalWindowTreeCheck4018 4021
    (terminalSubtree4018 farTerminalMultiplierTree4018 [false, false, false, true, false, false]) = true := by
  decide +kernel

#print axioms terminal_window_checked_4021_part06

end OMA.Erdos1052Z11TerminalExclusion4018
