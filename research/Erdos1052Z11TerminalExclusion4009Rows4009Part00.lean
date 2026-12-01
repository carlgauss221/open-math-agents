import Erdos1052Z11TerminalExclusion4009Kernel

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11FarTerminalMultiplierData4009 (farTerminalMultiplierTree4009)
open OMA.Erdos1052Z11TerminalExclusion4018 (terminalSubtree4018)

set_option maxRecDepth 36000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 7000

theorem terminal_window_checked_4009_part00 : terminalWindowTreeCheck4009 4009
    (terminalSubtree4018 farTerminalMultiplierTree4009 [false, false, false, false, false, false, false, false, false]) = true := by
  decide +kernel

#print axioms terminal_window_checked_4009_part00

end OMA.Erdos1052Z11TerminalExclusion4009
