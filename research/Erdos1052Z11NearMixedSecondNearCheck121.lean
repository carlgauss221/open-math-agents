import Erdos1052Z11NearMixedSecondNearCheck120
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

theorem modularSecondNearHeads153Row16Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,487300670404803166207,527497616439822516223) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row17Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,487300670404803166207,574669824898593973831) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row18Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,487300670404803166207,648147725985517666303) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row19Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,487300670404803166207,891203123142730227457) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row20Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,487300670404803166207,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row21Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,487300670404803166207,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row22Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,487300670404803166207,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads153Row23Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,487300670404803166207,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads153Checked :
    squareSecondNearHeads153.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads153, List.all_cons, List.all_nil, modularSecondNearHeads153Row0Complete, modularSecondNearHeads153Row1Complete, modularSecondNearHeads153Row2Complete, modularSecondNearHeads153Row3Complete, modularSecondNearHeads153Row4Complete, modularSecondNearHeads153Row5Complete, modularSecondNearHeads153Row6Complete, modularSecondNearHeads153Row7Complete, modularSecondNearHeads153Row8Complete, modularSecondNearHeads153Row9Complete, modularSecondNearHeads153Row10Complete, modularSecondNearHeads153Row11Complete, modularSecondNearHeads153Row12Complete, modularSecondNearHeads153Row13Complete, modularSecondNearHeads153Row14Complete, modularSecondNearHeads153Row15Complete, modularSecondNearHeads153Row16Complete, modularSecondNearHeads153Row17Complete, modularSecondNearHeads153Row18Complete, modularSecondNearHeads153Row19Complete, modularSecondNearHeads153Row20Complete, modularSecondNearHeads153Row21Complete, modularSecondNearHeads153Row22Complete, modularSecondNearHeads153Row23Complete, Bool.and_self]

theorem modularSecondNearHeads154Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,487300670404803166207,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,487300670404803166207,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,487300670404803166207,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,527497616439822516223,574669824898593973831) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
