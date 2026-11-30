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

theorem squareFirstNearHeads250Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,421232720687428272127,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads250Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,421232720687428272127,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads250Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,421232720687428272127,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads250Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,421232720687428272127,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads250Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,421232720687428272127,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads250Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,421232720687428272127,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads250Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,421232720687428272127,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads250Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,421232720687428272127,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads250Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,421232720687428272127,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads250Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,421232720687428272127,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstNearHeads250Row10Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 (nearPrefixProducts 57541523965341613 25364273089539473407 [383634630657928331263,487300670404803166207,498650091216252698623])).drop 0).take 3).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (383634630657928331263,487300670404803166207,498650091216252698623)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
