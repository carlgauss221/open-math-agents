import Erdos1052Z11TerminalExclusion4009Rows4012Part00
import Erdos1052Z11TerminalExclusion4009Rows4012Part01
import Erdos1052Z11TerminalExclusion4009Rows4012Part02
import Erdos1052Z11TerminalExclusion4009Rows4012Part03
import Erdos1052Z11TerminalExclusion4009Rows4012Part04
import Erdos1052Z11TerminalExclusion4009Rows4012Part05
import Erdos1052Z11TerminalExclusion4009Rows4012Part06
import Erdos1052Z11TerminalExclusion4009Rows4012Part07
import Erdos1052Z11TerminalExclusion4009Rows4012Part08
import Erdos1052Z11TerminalExclusion4009Rows4012Part09
import Erdos1052Z11TerminalExclusion4009Rows4012Part10
import Erdos1052Z11TerminalExclusion4009Rows4012Part11
import Erdos1052Z11TerminalExclusion4009Rows4012Part12
import Erdos1052Z11TerminalExclusion4009Rows4012Part13
import Erdos1052Z11TerminalExclusion4009Rows4012Part14
import Erdos1052Z11TerminalExclusion4009Rows4012Part15
import Erdos1052Z11TerminalExclusion4009Rows4012Part16
import Erdos1052Z11TerminalExclusion4009Rows4012Part17
import Erdos1052Z11TerminalExclusion4009Rows4012Part18
import Erdos1052Z11TerminalExclusion4009Rows4012Part19
import Erdos1052Z11TerminalExclusion4009Rows4012Part20
import Erdos1052Z11TerminalExclusion4009Rows4012Part21
import Erdos1052Z11TerminalExclusion4009Rows4012Part22
import Erdos1052Z11TerminalExclusion4009Rows4012Part23
import Erdos1052Z11TerminalExclusion4009Rows4012Part24
import Erdos1052Z11TerminalExclusion4009Rows4012Part25
import Erdos1052Z11TerminalExclusion4009Rows4012Part26
import Erdos1052Z11TerminalExclusion4009Rows4012Part27
import Erdos1052Z11TerminalExclusion4009Rows4012Part28
import Erdos1052Z11TerminalExclusion4009Rows4012Part29
import Erdos1052Z11TerminalExclusion4009Rows4012Part30
import Erdos1052Z11TerminalExclusion4009Rows4012Part31
import Erdos1052Z11TerminalExclusion4009Rows4012Part32
import Erdos1052Z11TerminalExclusion4009Rows4012Part33
import Erdos1052Z11TerminalExclusion4009Rows4012Part34
import Erdos1052Z11TerminalExclusion4009Rows4012Part35
import Erdos1052Z11TerminalExclusion4009Rows4012Part36
import Erdos1052Z11TerminalExclusion4009Rows4012Part37

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11FarTerminalMultiplierData4009 (farTerminalMultiplierTree4009)

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem terminal_window_weight_checked_4012 :
    terminalWindowTreeCheck4009 4012 farTerminalMultiplierTree4009 = true :=
  (terminal_window_tree_join_4009 (size := 21156) (pivot := 66701741337748884733154679616275455984731)
    (terminal_window_tree_join_4009 (size := 10578) (pivot := 22074858126802301329698819386586227953)
      (terminal_window_tree_join_4009 (size := 5289) (pivot := 52562533838892513669390889003614451)
        (terminal_window_tree_join_4009 (size := 2644) (pivot := 51734791358381754824255013106843)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 14134224861347924895830926591)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 75323123291853724916633929)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 404567556728610157576627)
                (terminal_window_tree_join_4009 (size := 165) (pivot := 2721148123422585257983)
                  terminal_window_checked_4012_part00
                  terminal_window_checked_4012_part01)
                (terminal_window_tree_join_4009 (size := 165) (pivot := 5616794627116874309042047)
                  terminal_window_checked_4012_part02
                  terminal_window_checked_4012_part03))
              (terminal_window_tree_join_4009 (size := 331) (pivot := 1974047978606152618779037471)
                (terminal_window_tree_join_4009 (size := 165) (pivot := 456612423385390282012385503)
                  terminal_window_checked_4012_part04
                  terminal_window_checked_4012_part05)
                (terminal_window_tree_join_4009 (size := 166) (pivot := 5275132652562606864585457663)
                  terminal_window_checked_4012_part06
                  terminal_window_checked_4012_part07)))
            (terminal_window_tree_join_4009 (size := 661) (pivot := 1140773837467167000762032841001)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 86992914048750452514406531027)
                terminal_window_checked_4012_part08
                terminal_window_checked_4012_part09)
              (terminal_window_tree_join_4009 (size := 331) (pivot := 9723990215664223727804221386649)
                terminal_window_checked_4012_part10
                terminal_window_checked_4012_part11)))
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 3235667045422254811330612337184769)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 696425931986269185688300147895167)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 223106505432384249465531738882049)
                terminal_window_checked_4012_part12
                terminal_window_checked_4012_part13)
              (terminal_window_tree_join_4009 (size := 331) (pivot := 1564973097629570136417616600037401)
                terminal_window_checked_4012_part14
                terminal_window_checked_4012_part15))
            (terminal_window_tree_join_4009 (size := 661) (pivot := 14705015961416702642709741782726089)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 7516622187555587970643935896925313)
                terminal_window_checked_4012_part16
                terminal_window_checked_4012_part17)
              terminal_window_checked_4012_part18)))
        (terminal_window_tree_join_4009 (size := 2645) (pivot := 2082984944403744339512705409014926621)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 400634219184669705297124427081554693)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 154113255755399889193701041032439401)
              terminal_window_checked_4012_part19
              terminal_window_checked_4012_part20)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 980564906810436729496423435055839009)
              terminal_window_checked_4012_part21
              terminal_window_checked_4012_part22))
          (terminal_window_tree_join_4009 (size := 1323) (pivot := 7641718085823781974852977225659514971)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 4039344299353233380125400992060798579)
              terminal_window_checked_4012_part23
              terminal_window_checked_4012_part24)
            (terminal_window_tree_join_4009 (size := 662) (pivot := 12820296467865586143045789749600956543)
              terminal_window_checked_4012_part25
              terminal_window_checked_4012_part26))))
      (terminal_window_tree_join_4009 (size := 5289) (pivot := 1000288056040641019211585435736118000909)
        (terminal_window_tree_join_4009 (size := 2644) (pivot := 135866081834566739542211315025781456897)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 60231566986400023005190017640928620123)
            terminal_window_checked_4012_part27
            terminal_window_checked_4012_part28)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 323938664592634017545465307632469821143)
            terminal_window_checked_4012_part29
            terminal_window_checked_4012_part30))
        (terminal_window_tree_join_4009 (size := 2645) (pivot := 9547623466776958110359169250116671138161)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 3031888697760997272285134146673667354973)
            terminal_window_checked_4012_part31
            terminal_window_checked_4012_part32)
          terminal_window_checked_4012_part33)))
    (terminal_window_tree_join_4009 (size := 10578) (pivot := 10034352791662390767847595305429293131030053)
      (terminal_window_tree_join_4009 (size := 5289) (pivot := 1301904226845626087491727136853094738956069)
        (terminal_window_tree_join_4009 (size := 2644) (pivot := 323198922095971162643952105918093729398017)
          terminal_window_checked_4012_part34
          terminal_window_checked_4012_part35)
        terminal_window_checked_4012_part36)
      terminal_window_checked_4012_part37))

#print axioms terminal_window_weight_checked_4012

end OMA.Erdos1052Z11TerminalExclusion4009
