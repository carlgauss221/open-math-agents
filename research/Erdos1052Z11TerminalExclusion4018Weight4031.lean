import Erdos1052Z11TerminalExclusion4018Rows4031Part00
import Erdos1052Z11TerminalExclusion4018Rows4031Part01
import Erdos1052Z11TerminalExclusion4018Rows4031Part02
import Erdos1052Z11TerminalExclusion4018Rows4031Part03
import Erdos1052Z11TerminalExclusion4018Rows4031Part04
import Erdos1052Z11TerminalExclusion4018Rows4031Part05
import Erdos1052Z11TerminalExclusion4018Rows4031Part06

namespace OMA.Erdos1052Z11TerminalExclusion4018

open OMA.Erdos1052Z11FarTerminalMultiplierData4018 (farTerminalMultiplierTree4018)

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem terminal_window_weight_checked_4031 :
    terminalWindowTreeCheck4018 4031 farTerminalMultiplierTree4018 = true :=
  (terminal_window_tree_join_4018 (size := 8466) (pivot := 3505002544374809196729628521150441217)
    (terminal_window_tree_join_4018 (size := 4233) (pivot := 6259892472195030665710970653532257)
      (terminal_window_tree_join_4018 (size := 2116) (pivot := 2921802187329764433363786797311)
        (terminal_window_tree_join_4018 (size := 1058) (pivot := 3218151321585865808921710591)
          (terminal_window_tree_join_4018 (size := 529) (pivot := 10602796765028952032934967)
            (terminal_window_tree_join_4018 (size := 264) (pivot := 87762416054060474957647)
              terminal_window_checked_4031_part00
              terminal_window_checked_4031_part01)
            terminal_window_checked_4031_part02)
          terminal_window_checked_4031_part03)
        terminal_window_checked_4031_part04)
      terminal_window_checked_4031_part05)
    terminal_window_checked_4031_part06)

#print axioms terminal_window_weight_checked_4031

end OMA.Erdos1052Z11TerminalExclusion4018
