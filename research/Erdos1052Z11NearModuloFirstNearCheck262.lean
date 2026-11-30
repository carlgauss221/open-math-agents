import Erdos1052Z11NearModuloFirstNearCheck260
import Erdos1052Z11NearModuloFirstNearCheck261
import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareFirstNearHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearModuloTraversal
  (thresholdProfileCheck thresholdHeadCheck thresholdHeadFourthCheck thresholdAtFifth thresholdAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem squareFirstNearHeads229Row12Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,527497616439822516223,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads229Checked :
    squareFirstNearHeads229.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads229, List.all_cons, List.all_nil, squareFirstNearHeads229Row0Complete, squareFirstNearHeads229Row1Complete, squareFirstNearHeads229Row2Complete, squareFirstNearHeads229Row3Complete, squareFirstNearHeads229Row4Complete, squareFirstNearHeads229Row5Complete, squareFirstNearHeads229Row6Complete, squareFirstNearHeads229Row7Complete, squareFirstNearHeads229Row8Complete, squareFirstNearHeads229Row9Complete, squareFirstNearHeads229Row10Complete, squareFirstNearHeads229Row11Complete, squareFirstNearHeads229Row12Complete, Bool.and_self]

theorem squareFirstNearHeads230Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,527497616439822516223,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,527497616439822516223,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,527497616439822516223,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,527497616439822516223,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,574669824898593973831,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,574669824898593973831,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,574669824898593973831,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,574669824898593973831,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,574669824898593973831,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,574669824898593973831,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,574669824898593973831,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row11Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,574669824898593973831,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row12Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,574669824898593973831,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row13Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,574669824898593973831,1149339649797187947661) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row14Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,648147725985517666303,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row15Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,648147725985517666303,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row16Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,648147725985517666303,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row17Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,648147725985517666303,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row18Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,648147725985517666303,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row19Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,648147725985517666303,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row20Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,648147725985517666303,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row21Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,648147725985517666303,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads230Row22Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,842465452428012702013,921302829984080986111) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
