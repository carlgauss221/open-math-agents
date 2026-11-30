import Erdos1052Z11NearModuloFirstNearCheck258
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

theorem squareFirstNearHeads227Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,487300670404803166207,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads227Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,487300670404803166207,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads227Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,487300670404803166207,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads227Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,487300670404803166207,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads227Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,487300670404803166207,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads227Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,487300670404803166207,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads227Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,487300670404803166207,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads227Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,487300670404803166207,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstNearHeads227Checked :
    squareFirstNearHeads227.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads227, List.all_cons, List.all_nil, squareFirstNearHeads227Row0Complete, squareFirstNearHeads227Row1Complete, squareFirstNearHeads227Row2Complete, squareFirstNearHeads227Row3Complete, squareFirstNearHeads227Row4Complete, squareFirstNearHeads227Row5Complete, squareFirstNearHeads227Row6Complete, squareFirstNearHeads227Row7Complete, squareFirstNearHeads227Row8Complete, Bool.and_self]

theorem squareFirstNearHeads228Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 527497616439822516223 (nearPrefixProducts 57541523965341613 25364273089539473407 [314422407899058274303,498650091216252698623,527497616439822516223])).drop 0).take 5).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (314422407899058274303,498650091216252698623,527497616439822516223)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
