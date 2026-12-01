import Erdos1052Z11TerminalExclusion4018Rows4021Part00
import Erdos1052Z11TerminalExclusion4018Rows4021Part01
import Erdos1052Z11TerminalExclusion4018Rows4021Part02
import Erdos1052Z11TerminalExclusion4018Rows4021Part03
import Erdos1052Z11TerminalExclusion4018Rows4021Part04
import Erdos1052Z11TerminalExclusion4018Rows4021Part05
import Erdos1052Z11TerminalExclusion4018Rows4021Part06
import Erdos1052Z11TerminalExclusion4018Rows4021Part07
import Erdos1052Z11TerminalExclusion4018Rows4021Part08
import Erdos1052Z11TerminalExclusion4018Rows4021Part09
import Erdos1052Z11TerminalExclusion4018Rows4021Part10
import Erdos1052Z11TerminalExclusion4018Rows4021Part11
import Erdos1052Z11TerminalExclusion4018Rows4021Part12
import Erdos1052Z11TerminalExclusion4018Rows4021Part13
import Erdos1052Z11TerminalExclusion4018Rows4021Part14
import Erdos1052Z11TerminalExclusion4018Rows4021Part15
import Erdos1052Z11TerminalExclusion4018Rows4021Part16

namespace OMA.Erdos1052Z11TerminalExclusion4018

open OMA.Erdos1052Z11FarTerminalMultiplierData4018 (farTerminalMultiplierTree4018)

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem terminal_window_weight_checked_4021 :
    terminalWindowTreeCheck4018 4021 farTerminalMultiplierTree4018 = true :=
  (terminal_window_tree_join_4018 (size := 8466) (pivot := 3505002544374809196729628521150441217)
    (terminal_window_tree_join_4018 (size := 4233) (pivot := 6259892472195030665710970653532257)
      (terminal_window_tree_join_4018 (size := 2116) (pivot := 2921802187329764433363786797311)
        (terminal_window_tree_join_4018 (size := 1058) (pivot := 3218151321585865808921710591)
          (terminal_window_tree_join_4018 (size := 529) (pivot := 10602796765028952032934967)
            (terminal_window_tree_join_4018 (size := 264) (pivot := 87762416054060474957647)
              (terminal_window_tree_join_4018 (size := 132) (pivot := 935394667426513682431)
                terminal_window_checked_4021_part00
                terminal_window_checked_4021_part01)
              (terminal_window_tree_join_4018 (size := 132) (pivot := 1176923785993362137022463)
                terminal_window_checked_4021_part02
                terminal_window_checked_4021_part03))
            (terminal_window_tree_join_4018 (size := 265) (pivot := 276560670199218069622419967)
              terminal_window_checked_4021_part04
              terminal_window_checked_4021_part05))
          (terminal_window_tree_join_4018 (size := 529) (pivot := 63267574654246719883141412671)
            (terminal_window_tree_join_4018 (size := 264) (pivot := 14134224861347924895830926591)
              terminal_window_checked_4021_part06
              terminal_window_checked_4021_part07)
            (terminal_window_tree_join_4018 (size := 265) (pivot := 277872438754674982039250208781)
              terminal_window_checked_4021_part08
              terminal_window_checked_4021_part09)))
        (terminal_window_tree_join_4018 (size := 1058) (pivot := 476974568103485155146565039667839)
          (terminal_window_tree_join_4018 (size := 529) (pivot := 51734791358381754824255013106843)
            terminal_window_checked_4021_part10
            terminal_window_checked_4021_part11)
          terminal_window_checked_4021_part12))
      (terminal_window_tree_join_4018 (size := 2117) (pivot := 282692883000831415607637294175808641)
        (terminal_window_tree_join_4018 (size := 1058) (pivot := 52562533861453162573418666891564929)
          terminal_window_checked_4021_part13
          terminal_window_checked_4021_part14)
        terminal_window_checked_4021_part15))
    terminal_window_checked_4021_part16)

#print axioms terminal_window_weight_checked_4021

end OMA.Erdos1052Z11TerminalExclusion4018
