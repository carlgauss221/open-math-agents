import Erdos1052Z11TerminalExclusion4009Rows4016Part00
import Erdos1052Z11TerminalExclusion4009Rows4016Part01
import Erdos1052Z11TerminalExclusion4009Rows4016Part02
import Erdos1052Z11TerminalExclusion4009Rows4016Part03
import Erdos1052Z11TerminalExclusion4009Rows4016Part04
import Erdos1052Z11TerminalExclusion4009Rows4016Part05
import Erdos1052Z11TerminalExclusion4009Rows4016Part06
import Erdos1052Z11TerminalExclusion4009Rows4016Part07
import Erdos1052Z11TerminalExclusion4009Rows4016Part08
import Erdos1052Z11TerminalExclusion4009Rows4016Part09
import Erdos1052Z11TerminalExclusion4009Rows4016Part10
import Erdos1052Z11TerminalExclusion4009Rows4016Part11
import Erdos1052Z11TerminalExclusion4009Rows4016Part12
import Erdos1052Z11TerminalExclusion4009Rows4016Part13
import Erdos1052Z11TerminalExclusion4009Rows4016Part14
import Erdos1052Z11TerminalExclusion4009Rows4016Part15
import Erdos1052Z11TerminalExclusion4009Rows4016Part16
import Erdos1052Z11TerminalExclusion4009Rows4016Part17
import Erdos1052Z11TerminalExclusion4009Rows4016Part18
import Erdos1052Z11TerminalExclusion4009Rows4016Part19
import Erdos1052Z11TerminalExclusion4009Rows4016Part20
import Erdos1052Z11TerminalExclusion4009Rows4016Part21
import Erdos1052Z11TerminalExclusion4009Rows4016Part22
import Erdos1052Z11TerminalExclusion4009Rows4016Part23

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11FarTerminalMultiplierData4009 (farTerminalMultiplierTree4009)

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem terminal_window_weight_checked_4016 :
    terminalWindowTreeCheck4009 4016 farTerminalMultiplierTree4009 = true :=
  (terminal_window_tree_join_4009 (size := 21156) (pivot := 66701741337748884733154679616275455984731)
    (terminal_window_tree_join_4009 (size := 10578) (pivot := 22074858126802301329698819386586227953)
      (terminal_window_tree_join_4009 (size := 5289) (pivot := 52562533838892513669390889003614451)
        (terminal_window_tree_join_4009 (size := 2644) (pivot := 51734791358381754824255013106843)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 14134224861347924895830926591)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 75323123291853724916633929)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 404567556728610157576627)
                (terminal_window_tree_join_4009 (size := 165) (pivot := 2721148123422585257983)
                  terminal_window_checked_4016_part00
                  terminal_window_checked_4016_part01)
                (terminal_window_tree_join_4009 (size := 165) (pivot := 5616794627116874309042047)
                  terminal_window_checked_4016_part02
                  terminal_window_checked_4016_part03))
              (terminal_window_tree_join_4009 (size := 331) (pivot := 1974047978606152618779037471)
                terminal_window_checked_4016_part04
                terminal_window_checked_4016_part05))
            (terminal_window_tree_join_4009 (size := 661) (pivot := 1140773837467167000762032841001)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 86992914048750452514406531027)
                terminal_window_checked_4016_part06
                terminal_window_checked_4016_part07)
              (terminal_window_tree_join_4009 (size := 331) (pivot := 9723990215664223727804221386649)
                terminal_window_checked_4016_part08
                terminal_window_checked_4016_part09)))
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 3235667045422254811330612337184769)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 696425931986269185688300147895167)
              terminal_window_checked_4016_part10
              terminal_window_checked_4016_part11)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 14705015961416702642709741782726089)
              terminal_window_checked_4016_part12
              terminal_window_checked_4016_part13)))
        (terminal_window_tree_join_4009 (size := 2645) (pivot := 2082984944403744339512705409014926621)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 400634219184669705297124427081554693)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 154113255755399889193701041032439401)
              terminal_window_checked_4016_part14
              terminal_window_checked_4016_part15)
            terminal_window_checked_4016_part16)
          (terminal_window_tree_join_4009 (size := 1323) (pivot := 7641718085823781974852977225659514971)
            terminal_window_checked_4016_part17
            terminal_window_checked_4016_part18)))
      (terminal_window_tree_join_4009 (size := 5289) (pivot := 1000288056040641019211585435736118000909)
        (terminal_window_tree_join_4009 (size := 2644) (pivot := 135866081834566739542211315025781456897)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 60231566986400023005190017640928620123)
            terminal_window_checked_4016_part19
            terminal_window_checked_4016_part20)
          terminal_window_checked_4016_part21)
        terminal_window_checked_4016_part22))
    terminal_window_checked_4016_part23)

#print axioms terminal_window_weight_checked_4016

end OMA.Erdos1052Z11TerminalExclusion4009
