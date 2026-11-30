import Erdos1052Z11NearMixedSecondNearCheck105
import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareSecondNearHeads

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

theorem modularSecondNearHeads137Row11Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,487300670404803166207,648147725985517666303) = true := by
  decide +kernel

theorem modularSecondNearHeads137Row12Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,487300670404803166207,891203123142730227457) = true := by
  decide +kernel

theorem modularSecondNearHeads137Checked :
    squareSecondNearHeads137.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads137, List.all_cons, List.all_nil, modularSecondNearHeads137Row0Complete, modularSecondNearHeads137Row1Complete, modularSecondNearHeads137Row2Complete, modularSecondNearHeads137Row3Complete, modularSecondNearHeads137Row4Complete, modularSecondNearHeads137Row5Complete, modularSecondNearHeads137Row6Complete, modularSecondNearHeads137Row7Complete, modularSecondNearHeads137Row8Complete, modularSecondNearHeads137Row9Complete, modularSecondNearHeads137Row10Complete, modularSecondNearHeads137Row11Complete, modularSecondNearHeads137Row12Complete, Bool.and_self]

theorem modularSecondNearHeads138Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,487300670404803166207,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,487300670404803166207,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,487300670404803166207,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,487300670404803166207,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,487300670404803166207,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,487300670404803166207,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,527497616439822516223,574669824898593973831) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,527497616439822516223,648147725985517666303) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,527497616439822516223,891203123142730227457) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,527497616439822516223,921302829984080986111) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row10Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,527497616439822516223,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads138Row11Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,527497616439822516223,942757631008264484863) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
