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

theorem squareFirstNearHeads259Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,487300670404803166207,574669824898593973831) = true := by
  decide +kernel

theorem squareFirstNearHeads259Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,487300670404803166207,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads259Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,487300670404803166207,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads259Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,487300670404803166207,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads259Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,487300670404803166207,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads259Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,487300670404803166207,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads259Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,487300670404803166207,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads259Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,487300670404803166207,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads259Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,487300670404803166207,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads259Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,487300670404803166207,1729323243444820508671) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
