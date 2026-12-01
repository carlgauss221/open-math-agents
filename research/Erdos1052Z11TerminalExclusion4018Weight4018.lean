import Erdos1052Z11TerminalExclusion4018Rows4018Part00
import Erdos1052Z11TerminalExclusion4018Rows4018Part01
import Erdos1052Z11TerminalExclusion4018Rows4018Part02
import Erdos1052Z11TerminalExclusion4018Rows4018Part03
import Erdos1052Z11TerminalExclusion4018Rows4018Part04
import Erdos1052Z11TerminalExclusion4018Rows4018Part05
import Erdos1052Z11TerminalExclusion4018Rows4018Part06
import Erdos1052Z11TerminalExclusion4018Rows4018Part07
import Erdos1052Z11TerminalExclusion4018Rows4018Part08
import Erdos1052Z11TerminalExclusion4018Rows4018Part09
import Erdos1052Z11TerminalExclusion4018Rows4018Part10
import Erdos1052Z11TerminalExclusion4018Rows4018Part11
import Erdos1052Z11TerminalExclusion4018Rows4018Part12
import Erdos1052Z11TerminalExclusion4018Rows4018Part13
import Erdos1052Z11TerminalExclusion4018Rows4018Part14
import Erdos1052Z11TerminalExclusion4018Rows4018Part15
import Erdos1052Z11TerminalExclusion4018Rows4018Part16
import Erdos1052Z11TerminalExclusion4018Rows4018Part17
import Erdos1052Z11TerminalExclusion4018Rows4018Part18
import Erdos1052Z11TerminalExclusion4018Rows4018Part19
import Erdos1052Z11TerminalExclusion4018Rows4018Part20
import Erdos1052Z11TerminalExclusion4018Rows4018Part21
import Erdos1052Z11TerminalExclusion4018Rows4018Part22

namespace OMA.Erdos1052Z11TerminalExclusion4018

open OMA.Erdos1052Z11FarTerminalMultiplierData4018 (farTerminalMultiplierTree4018)

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem terminal_window_weight_checked_4018 :
    terminalWindowTreeCheck4018 4018 farTerminalMultiplierTree4018 = true :=
  (terminal_window_tree_join_4018 (size := 8466) (pivot := 3505002544374809196729628521150441217)
    (terminal_window_tree_join_4018 (size := 4233) (pivot := 6259892472195030665710970653532257)
      (terminal_window_tree_join_4018 (size := 2116) (pivot := 2921802187329764433363786797311)
        (terminal_window_tree_join_4018 (size := 1058) (pivot := 3218151321585865808921710591)
          (terminal_window_tree_join_4018 (size := 529) (pivot := 10602796765028952032934967)
            (terminal_window_tree_join_4018 (size := 264) (pivot := 87762416054060474957647)
              (terminal_window_tree_join_4018 (size := 132) (pivot := 935394667426513682431)
                terminal_window_checked_4018_part00
                terminal_window_checked_4018_part01)
              (terminal_window_tree_join_4018 (size := 132) (pivot := 1176923785993362137022463)
                terminal_window_checked_4018_part02
                terminal_window_checked_4018_part03))
            (terminal_window_tree_join_4018 (size := 265) (pivot := 276560670199218069622419967)
              terminal_window_checked_4018_part04
              terminal_window_checked_4018_part05))
          (terminal_window_tree_join_4018 (size := 529) (pivot := 63267574654246719883141412671)
            (terminal_window_tree_join_4018 (size := 264) (pivot := 14134224861347924895830926591)
              terminal_window_checked_4018_part06
              terminal_window_checked_4018_part07)
            (terminal_window_tree_join_4018 (size := 265) (pivot := 277872438754674982039250208781)
              terminal_window_checked_4018_part08
              terminal_window_checked_4018_part09)))
        (terminal_window_tree_join_4018 (size := 1058) (pivot := 476974568103485155146565039667839)
          (terminal_window_tree_join_4018 (size := 529) (pivot := 51734791358381754824255013106843)
            terminal_window_checked_4018_part10
            terminal_window_checked_4018_part11)
          (terminal_window_tree_join_4018 (size := 529) (pivot := 1737604401627925077365733510124507)
            terminal_window_checked_4018_part12
            terminal_window_checked_4018_part13)))
      (terminal_window_tree_join_4018 (size := 2117) (pivot := 282692883000831415607637294175808641)
        (terminal_window_tree_join_4018 (size := 1058) (pivot := 52562533861453162573418666891564929)
          (terminal_window_tree_join_4018 (size := 529) (pivot := 19264156724453608709357771507632897)
            terminal_window_checked_4018_part14
            terminal_window_checked_4018_part15)
          terminal_window_checked_4018_part16)
        (terminal_window_tree_join_4018 (size := 1059) (pivot := 1209720591958141094005142522884632061)
          terminal_window_checked_4018_part17
          terminal_window_checked_4018_part18)))
    (terminal_window_tree_join_4018 (size := 4233) (pivot := 101760773036197721516787331718796205129)
      (terminal_window_tree_join_4018 (size := 2116) (pivot := 22074858128150328182917359958405152769)
        (terminal_window_tree_join_4018 (size := 1058) (pivot := 9786188122920420553838544915263395021)
          terminal_window_checked_4018_part19
          terminal_window_checked_4018_part20)
        terminal_window_checked_4018_part21)
      terminal_window_checked_4018_part22))

#print axioms terminal_window_weight_checked_4018

end OMA.Erdos1052Z11TerminalExclusion4018
