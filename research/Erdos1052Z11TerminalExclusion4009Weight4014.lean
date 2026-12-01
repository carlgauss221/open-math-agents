import Erdos1052Z11TerminalExclusion4009Rows4014Part00
import Erdos1052Z11TerminalExclusion4009Rows4014Part01
import Erdos1052Z11TerminalExclusion4009Rows4014Part02
import Erdos1052Z11TerminalExclusion4009Rows4014Part03
import Erdos1052Z11TerminalExclusion4009Rows4014Part04
import Erdos1052Z11TerminalExclusion4009Rows4014Part05
import Erdos1052Z11TerminalExclusion4009Rows4014Part06
import Erdos1052Z11TerminalExclusion4009Rows4014Part07
import Erdos1052Z11TerminalExclusion4009Rows4014Part08
import Erdos1052Z11TerminalExclusion4009Rows4014Part09
import Erdos1052Z11TerminalExclusion4009Rows4014Part10
import Erdos1052Z11TerminalExclusion4009Rows4014Part11
import Erdos1052Z11TerminalExclusion4009Rows4014Part12
import Erdos1052Z11TerminalExclusion4009Rows4014Part13
import Erdos1052Z11TerminalExclusion4009Rows4014Part14
import Erdos1052Z11TerminalExclusion4009Rows4014Part15
import Erdos1052Z11TerminalExclusion4009Rows4014Part16
import Erdos1052Z11TerminalExclusion4009Rows4014Part17
import Erdos1052Z11TerminalExclusion4009Rows4014Part18
import Erdos1052Z11TerminalExclusion4009Rows4014Part19
import Erdos1052Z11TerminalExclusion4009Rows4014Part20
import Erdos1052Z11TerminalExclusion4009Rows4014Part21
import Erdos1052Z11TerminalExclusion4009Rows4014Part22
import Erdos1052Z11TerminalExclusion4009Rows4014Part23
import Erdos1052Z11TerminalExclusion4009Rows4014Part24
import Erdos1052Z11TerminalExclusion4009Rows4014Part25
import Erdos1052Z11TerminalExclusion4009Rows4014Part26
import Erdos1052Z11TerminalExclusion4009Rows4014Part27
import Erdos1052Z11TerminalExclusion4009Rows4014Part28
import Erdos1052Z11TerminalExclusion4009Rows4014Part29
import Erdos1052Z11TerminalExclusion4009Rows4014Part30

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11FarTerminalMultiplierData4009 (farTerminalMultiplierTree4009)

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem terminal_window_weight_checked_4014 :
    terminalWindowTreeCheck4009 4014 farTerminalMultiplierTree4009 = true :=
  (terminal_window_tree_join_4009 (size := 21156) (pivot := 66701741337748884733154679616275455984731)
    (terminal_window_tree_join_4009 (size := 10578) (pivot := 22074858126802301329698819386586227953)
      (terminal_window_tree_join_4009 (size := 5289) (pivot := 52562533838892513669390889003614451)
        (terminal_window_tree_join_4009 (size := 2644) (pivot := 51734791358381754824255013106843)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 14134224861347924895830926591)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 75323123291853724916633929)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 404567556728610157576627)
                (terminal_window_tree_join_4009 (size := 165) (pivot := 2721148123422585257983)
                  terminal_window_checked_4014_part00
                  terminal_window_checked_4014_part01)
                (terminal_window_tree_join_4009 (size := 165) (pivot := 5616794627116874309042047)
                  terminal_window_checked_4014_part02
                  terminal_window_checked_4014_part03))
              (terminal_window_tree_join_4009 (size := 331) (pivot := 1974047978606152618779037471)
                (terminal_window_tree_join_4009 (size := 165) (pivot := 456612423385390282012385503)
                  terminal_window_checked_4014_part04
                  terminal_window_checked_4014_part05)
                terminal_window_checked_4014_part06))
            (terminal_window_tree_join_4009 (size := 661) (pivot := 1140773837467167000762032841001)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 86992914048750452514406531027)
                terminal_window_checked_4014_part07
                terminal_window_checked_4014_part08)
              (terminal_window_tree_join_4009 (size := 331) (pivot := 9723990215664223727804221386649)
                terminal_window_checked_4014_part09
                terminal_window_checked_4014_part10)))
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 3235667045422254811330612337184769)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 696425931986269185688300147895167)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 223106505432384249465531738882049)
                terminal_window_checked_4014_part11
                terminal_window_checked_4014_part12)
              terminal_window_checked_4014_part13)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 14705015961416702642709741782726089)
              terminal_window_checked_4014_part14
              terminal_window_checked_4014_part15)))
        (terminal_window_tree_join_4009 (size := 2645) (pivot := 2082984944403744339512705409014926621)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 400634219184669705297124427081554693)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 154113255755399889193701041032439401)
              terminal_window_checked_4014_part16
              terminal_window_checked_4014_part17)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 980564906810436729496423435055839009)
              terminal_window_checked_4014_part18
              terminal_window_checked_4014_part19))
          (terminal_window_tree_join_4009 (size := 1323) (pivot := 7641718085823781974852977225659514971)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 4039344299353233380125400992060798579)
              terminal_window_checked_4014_part20
              terminal_window_checked_4014_part21)
            terminal_window_checked_4014_part22)))
      (terminal_window_tree_join_4009 (size := 5289) (pivot := 1000288056040641019211585435736118000909)
        (terminal_window_tree_join_4009 (size := 2644) (pivot := 135866081834566739542211315025781456897)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 60231566986400023005190017640928620123)
            terminal_window_checked_4014_part23
            terminal_window_checked_4014_part24)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 323938664592634017545465307632469821143)
            terminal_window_checked_4014_part25
            terminal_window_checked_4014_part26))
        (terminal_window_tree_join_4009 (size := 2645) (pivot := 9547623466776958110359169250116671138161)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 3031888697760997272285134146673667354973)
            terminal_window_checked_4014_part27
            terminal_window_checked_4014_part28)
          terminal_window_checked_4014_part29)))
    terminal_window_checked_4014_part30)

#print axioms terminal_window_weight_checked_4014

end OMA.Erdos1052Z11TerminalExclusion4009
