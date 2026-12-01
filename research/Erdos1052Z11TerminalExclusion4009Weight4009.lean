import Erdos1052Z11TerminalExclusion4009Rows4009Part00
import Erdos1052Z11TerminalExclusion4009Rows4009Part01
import Erdos1052Z11TerminalExclusion4009Rows4009Part02
import Erdos1052Z11TerminalExclusion4009Rows4009Part03
import Erdos1052Z11TerminalExclusion4009Rows4009Part04
import Erdos1052Z11TerminalExclusion4009Rows4009Part05
import Erdos1052Z11TerminalExclusion4009Rows4009Part06
import Erdos1052Z11TerminalExclusion4009Rows4009Part07
import Erdos1052Z11TerminalExclusion4009Rows4009Part08
import Erdos1052Z11TerminalExclusion4009Rows4009Part09
import Erdos1052Z11TerminalExclusion4009Rows4009Part10
import Erdos1052Z11TerminalExclusion4009Rows4009Part11
import Erdos1052Z11TerminalExclusion4009Rows4009Part12
import Erdos1052Z11TerminalExclusion4009Rows4009Part13
import Erdos1052Z11TerminalExclusion4009Rows4009Part14
import Erdos1052Z11TerminalExclusion4009Rows4009Part15
import Erdos1052Z11TerminalExclusion4009Rows4009Part16
import Erdos1052Z11TerminalExclusion4009Rows4009Part17
import Erdos1052Z11TerminalExclusion4009Rows4009Part18
import Erdos1052Z11TerminalExclusion4009Rows4009Part19
import Erdos1052Z11TerminalExclusion4009Rows4009Part20
import Erdos1052Z11TerminalExclusion4009Rows4009Part21
import Erdos1052Z11TerminalExclusion4009Rows4009Part22
import Erdos1052Z11TerminalExclusion4009Rows4009Part23
import Erdos1052Z11TerminalExclusion4009Rows4009Part24
import Erdos1052Z11TerminalExclusion4009Rows4009Part25
import Erdos1052Z11TerminalExclusion4009Rows4009Part26
import Erdos1052Z11TerminalExclusion4009Rows4009Part27
import Erdos1052Z11TerminalExclusion4009Rows4009Part28
import Erdos1052Z11TerminalExclusion4009Rows4009Part29
import Erdos1052Z11TerminalExclusion4009Rows4009Part30
import Erdos1052Z11TerminalExclusion4009Rows4009Part31
import Erdos1052Z11TerminalExclusion4009Rows4009Part32
import Erdos1052Z11TerminalExclusion4009Rows4009Part33
import Erdos1052Z11TerminalExclusion4009Rows4009Part34
import Erdos1052Z11TerminalExclusion4009Rows4009Part35
import Erdos1052Z11TerminalExclusion4009Rows4009Part36
import Erdos1052Z11TerminalExclusion4009Rows4009Part37
import Erdos1052Z11TerminalExclusion4009Rows4009Part38
import Erdos1052Z11TerminalExclusion4009Rows4009Part39
import Erdos1052Z11TerminalExclusion4009Rows4009Part40
import Erdos1052Z11TerminalExclusion4009Rows4009Part41
import Erdos1052Z11TerminalExclusion4009Rows4009Part42
import Erdos1052Z11TerminalExclusion4009Rows4009Part43
import Erdos1052Z11TerminalExclusion4009Rows4009Part44
import Erdos1052Z11TerminalExclusion4009Rows4009Part45
import Erdos1052Z11TerminalExclusion4009Rows4009Part46
import Erdos1052Z11TerminalExclusion4009Rows4009Part47
import Erdos1052Z11TerminalExclusion4009Rows4009Part48
import Erdos1052Z11TerminalExclusion4009Rows4009Part49
import Erdos1052Z11TerminalExclusion4009Rows4009Part50
import Erdos1052Z11TerminalExclusion4009Rows4009Part51
import Erdos1052Z11TerminalExclusion4009Rows4009Part52
import Erdos1052Z11TerminalExclusion4009Rows4009Part53
import Erdos1052Z11TerminalExclusion4009Rows4009Part54
import Erdos1052Z11TerminalExclusion4009Rows4009Part55
import Erdos1052Z11TerminalExclusion4009Rows4009Part56
import Erdos1052Z11TerminalExclusion4009Rows4009Part57
import Erdos1052Z11TerminalExclusion4009Rows4009Part58
import Erdos1052Z11TerminalExclusion4009Rows4009Part59

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11FarTerminalMultiplierData4009 (farTerminalMultiplierTree4009)

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem terminal_window_weight_checked_4009 :
    terminalWindowTreeCheck4009 4009 farTerminalMultiplierTree4009 = true :=
  (terminal_window_tree_join_4009 (size := 21156) (pivot := 66701741337748884733154679616275455984731)
    (terminal_window_tree_join_4009 (size := 10578) (pivot := 22074858126802301329698819386586227953)
      (terminal_window_tree_join_4009 (size := 5289) (pivot := 52562533838892513669390889003614451)
        (terminal_window_tree_join_4009 (size := 2644) (pivot := 51734791358381754824255013106843)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 14134224861347924895830926591)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 75323123291853724916633929)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 404567556728610157576627)
                (terminal_window_tree_join_4009 (size := 165) (pivot := 2721148123422585257983)
                  (terminal_window_tree_join_4009 (size := 82) (pivot := 94105045522458889117)
                    terminal_window_checked_4009_part00
                    terminal_window_checked_4009_part01)
                  terminal_window_checked_4009_part02)
                (terminal_window_tree_join_4009 (size := 165) (pivot := 5616794627116874309042047)
                  terminal_window_checked_4009_part03
                  terminal_window_checked_4009_part04))
              (terminal_window_tree_join_4009 (size := 331) (pivot := 1974047978606152618779037471)
                (terminal_window_tree_join_4009 (size := 165) (pivot := 456612423385390282012385503)
                  terminal_window_checked_4009_part05
                  terminal_window_checked_4009_part06)
                (terminal_window_tree_join_4009 (size := 166) (pivot := 5275132652562606864585457663)
                  terminal_window_checked_4009_part07
                  terminal_window_checked_4009_part08)))
            (terminal_window_tree_join_4009 (size := 661) (pivot := 1140773837467167000762032841001)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 86992914048750452514406531027)
                (terminal_window_tree_join_4009 (size := 165) (pivot := 38869118386786857269185445887)
                  terminal_window_checked_4009_part09
                  terminal_window_checked_4009_part10)
                (terminal_window_tree_join_4009 (size := 165) (pivot := 183899799159804369678327918001)
                  terminal_window_checked_4009_part11
                  terminal_window_checked_4009_part12))
              (terminal_window_tree_join_4009 (size := 331) (pivot := 9723990215664223727804221386649)
                (terminal_window_tree_join_4009 (size := 165) (pivot := 3318605303930376512011260916081)
                  terminal_window_checked_4009_part13
                  terminal_window_checked_4009_part14)
                terminal_window_checked_4009_part15)))
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 3235667045422254811330612337184769)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 696425931986269185688300147895167)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 223106505432384249465531738882049)
                terminal_window_checked_4009_part16
                terminal_window_checked_4009_part17)
              (terminal_window_tree_join_4009 (size := 331) (pivot := 1564973097629570136417616600037401)
                terminal_window_checked_4009_part18
                terminal_window_checked_4009_part19))
            (terminal_window_tree_join_4009 (size := 661) (pivot := 14705015961416702642709741782726089)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 7516622187555587970643935896925313)
                terminal_window_checked_4009_part20
                terminal_window_checked_4009_part21)
              (terminal_window_tree_join_4009 (size := 331) (pivot := 28020511786245214995589519148523013)
                terminal_window_checked_4009_part22
                terminal_window_checked_4009_part23))))
        (terminal_window_tree_join_4009 (size := 2645) (pivot := 2082984944403744339512705409014926621)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 400634219184669705297124427081554693)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 154113255755399889193701041032439401)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 97175678573245096694947143289296769)
                terminal_window_checked_4009_part24
                terminal_window_checked_4009_part25)
              (terminal_window_tree_join_4009 (size := 331) (pivot := 252618805040994577540966152714305101)
                terminal_window_checked_4009_part26
                terminal_window_checked_4009_part27))
            (terminal_window_tree_join_4009 (size := 661) (pivot := 980564906810436729496423435055839009)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 616452961423860399097421756140867057)
                terminal_window_checked_4009_part28
                terminal_window_checked_4009_part29)
              (terminal_window_tree_join_4009 (size := 331) (pivot := 1469782138473151654687362680088022261)
                terminal_window_checked_4009_part30
                terminal_window_checked_4009_part31)))
          (terminal_window_tree_join_4009 (size := 1323) (pivot := 7641718085823781974852977225659514971)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 4039344299353233380125400992060798579)
              (terminal_window_tree_join_4009 (size := 330) (pivot := 2864104585901968803014840604012100573)
                terminal_window_checked_4009_part32
                terminal_window_checked_4009_part33)
              (terminal_window_tree_join_4009 (size := 331) (pivot := 5557613638185650649808897492812712477)
                terminal_window_checked_4009_part34
                terminal_window_checked_4009_part35))
            (terminal_window_tree_join_4009 (size := 662) (pivot := 12820296467865586143045789749600956543)
              (terminal_window_tree_join_4009 (size := 331) (pivot := 10116709168984397432538806329118957389)
                terminal_window_checked_4009_part36
                terminal_window_checked_4009_part37)
              terminal_window_checked_4009_part38))))
      (terminal_window_tree_join_4009 (size := 5289) (pivot := 1000288056040641019211585435736118000909)
        (terminal_window_tree_join_4009 (size := 2644) (pivot := 135866081834566739542211315025781456897)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 60231566986400023005190017640928620123)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 35255814825340660639293903706719674701)
              terminal_window_checked_4009_part39
              terminal_window_checked_4009_part40)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 91651337553764750938558729085769634651)
              terminal_window_checked_4009_part41
              terminal_window_checked_4009_part42))
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 323938664592634017545465307632469821143)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 203522128436116100317445717226213605377)
              terminal_window_checked_4009_part43
              terminal_window_checked_4009_part44)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 513742152561621041330356916650962645217)
              terminal_window_checked_4009_part45
              terminal_window_checked_4009_part46)))
        (terminal_window_tree_join_4009 (size := 2645) (pivot := 9547623466776958110359169250116671138161)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 3031888697760997272285134146673667354973)
            (terminal_window_tree_join_4009 (size := 661) (pivot := 1735931713423400336871924976946880843859)
              terminal_window_checked_4009_part47
              terminal_window_checked_4009_part48)
            terminal_window_checked_4009_part49)
          (terminal_window_tree_join_4009 (size := 1323) (pivot := 25474021084820222193096247582085884179043)
            terminal_window_checked_4009_part50
            terminal_window_checked_4009_part51))))
    (terminal_window_tree_join_4009 (size := 10578) (pivot := 10034352791662390767847595305429293131030053)
      (terminal_window_tree_join_4009 (size := 5289) (pivot := 1301904226845626087491727136853094738956069)
        (terminal_window_tree_join_4009 (size := 2644) (pivot := 323198922095971162643952105918093729398017)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 152761988588742451769549741700344617249537)
            terminal_window_checked_4009_part52
            terminal_window_checked_4009_part53)
          (terminal_window_tree_join_4009 (size := 1322) (pivot := 665691768081519263706697069159594592938897)
            terminal_window_checked_4009_part54
            terminal_window_checked_4009_part55))
        (terminal_window_tree_join_4009 (size := 2645) (pivot := 3903613377454349220856103287919683384544101)
          terminal_window_checked_4009_part56
          terminal_window_checked_4009_part57))
      (terminal_window_tree_join_4009 (size := 5289) (pivot := 47676274935740294681414978544775301541434851)
        terminal_window_checked_4009_part58
        terminal_window_checked_4009_part59)))

#print axioms terminal_window_weight_checked_4009

end OMA.Erdos1052Z11TerminalExclusion4009
