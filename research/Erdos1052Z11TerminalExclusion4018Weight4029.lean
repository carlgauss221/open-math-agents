import Erdos1052Z11TerminalExclusion4018Rows4029Part00
import Erdos1052Z11TerminalExclusion4018Rows4029Part01
import Erdos1052Z11TerminalExclusion4018Rows4029Part02
import Erdos1052Z11TerminalExclusion4018Rows4029Part03
import Erdos1052Z11TerminalExclusion4018Rows4029Part04
import Erdos1052Z11TerminalExclusion4018Rows4029Part05
import Erdos1052Z11TerminalExclusion4018Rows4029Part06
import Erdos1052Z11TerminalExclusion4018Rows4029Part07

namespace OMA.Erdos1052Z11TerminalExclusion4018

open OMA.Erdos1052Z11FarTerminalMultiplierData4018 (farTerminalMultiplierTree4018)

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem terminal_window_weight_checked_4029 :
    terminalWindowTreeCheck4018 4029 farTerminalMultiplierTree4018 = true :=
  (terminal_window_tree_join_4018 (size := 8466) (pivot := 3505002544374809196729628521150441217)
    (terminal_window_tree_join_4018 (size := 4233) (pivot := 6259892472195030665710970653532257)
      (terminal_window_tree_join_4018 (size := 2116) (pivot := 2921802187329764433363786797311)
        (terminal_window_tree_join_4018 (size := 1058) (pivot := 3218151321585865808921710591)
          (terminal_window_tree_join_4018 (size := 529) (pivot := 10602796765028952032934967)
            (terminal_window_tree_join_4018 (size := 264) (pivot := 87762416054060474957647)
              (terminal_window_tree_join_4018 (size := 132) (pivot := 935394667426513682431)
                terminal_window_checked_4029_part00
                terminal_window_checked_4029_part01)
              terminal_window_checked_4029_part02)
            terminal_window_checked_4029_part03)
          terminal_window_checked_4029_part04)
        terminal_window_checked_4029_part05)
      terminal_window_checked_4029_part06)
    terminal_window_checked_4029_part07)

#print axioms terminal_window_weight_checked_4029

end OMA.Erdos1052Z11TerminalExclusion4018
