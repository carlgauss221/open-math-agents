import Erdos1052Z11TerminalExclusion4018Rows4023Part00
import Erdos1052Z11TerminalExclusion4018Rows4023Part01
import Erdos1052Z11TerminalExclusion4018Rows4023Part02
import Erdos1052Z11TerminalExclusion4018Rows4023Part03
import Erdos1052Z11TerminalExclusion4018Rows4023Part04
import Erdos1052Z11TerminalExclusion4018Rows4023Part05
import Erdos1052Z11TerminalExclusion4018Rows4023Part06
import Erdos1052Z11TerminalExclusion4018Rows4023Part07
import Erdos1052Z11TerminalExclusion4018Rows4023Part08
import Erdos1052Z11TerminalExclusion4018Rows4023Part09
import Erdos1052Z11TerminalExclusion4018Rows4023Part10
import Erdos1052Z11TerminalExclusion4018Rows4023Part11
import Erdos1052Z11TerminalExclusion4018Rows4023Part12
import Erdos1052Z11TerminalExclusion4018Rows4023Part13

namespace OMA.Erdos1052Z11TerminalExclusion4018

open OMA.Erdos1052Z11FarTerminalMultiplierData4018 (farTerminalMultiplierTree4018)

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem terminal_window_weight_checked_4023 :
    terminalWindowTreeCheck4018 4023 farTerminalMultiplierTree4018 = true :=
  (terminal_window_tree_join_4018 (size := 8466) (pivot := 3505002544374809196729628521150441217)
    (terminal_window_tree_join_4018 (size := 4233) (pivot := 6259892472195030665710970653532257)
      (terminal_window_tree_join_4018 (size := 2116) (pivot := 2921802187329764433363786797311)
        (terminal_window_tree_join_4018 (size := 1058) (pivot := 3218151321585865808921710591)
          (terminal_window_tree_join_4018 (size := 529) (pivot := 10602796765028952032934967)
            (terminal_window_tree_join_4018 (size := 264) (pivot := 87762416054060474957647)
              (terminal_window_tree_join_4018 (size := 132) (pivot := 935394667426513682431)
                terminal_window_checked_4023_part00
                terminal_window_checked_4023_part01)
              terminal_window_checked_4023_part02)
            (terminal_window_tree_join_4018 (size := 265) (pivot := 276560670199218069622419967)
              terminal_window_checked_4023_part03
              terminal_window_checked_4023_part04))
          (terminal_window_tree_join_4018 (size := 529) (pivot := 63267574654246719883141412671)
            (terminal_window_tree_join_4018 (size := 264) (pivot := 14134224861347924895830926591)
              terminal_window_checked_4023_part05
              terminal_window_checked_4023_part06)
            terminal_window_checked_4023_part07))
        (terminal_window_tree_join_4018 (size := 1058) (pivot := 476974568103485155146565039667839)
          (terminal_window_tree_join_4018 (size := 529) (pivot := 51734791358381754824255013106843)
            terminal_window_checked_4023_part08
            terminal_window_checked_4023_part09)
          terminal_window_checked_4023_part10))
      (terminal_window_tree_join_4018 (size := 2117) (pivot := 282692883000831415607637294175808641)
        terminal_window_checked_4023_part11
        terminal_window_checked_4023_part12))
    terminal_window_checked_4023_part13)

#print axioms terminal_window_weight_checked_4023

end OMA.Erdos1052Z11TerminalExclusion4018
