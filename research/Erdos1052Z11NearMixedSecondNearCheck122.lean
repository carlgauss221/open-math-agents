import Erdos1052Z11NearMixedSecondNearCheck121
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

theorem modularSecondNearHeads154Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,527497616439822516223,648147725985517666303) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,527497616439822516223,891203123142730227457) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,527497616439822516223,921302829984080986111) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,527497616439822516223,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,527497616439822516223,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,527497616439822516223,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row10Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,527497616439822516223,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row11Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,527497616439822516223,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row12Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,527497616439822516223,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row13Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,527497616439822516223,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row14Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,574669824898593973831,648147725985517666303) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row15Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,574669824898593973831,921302829984080986111) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row16Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,574669824898593973831,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row17Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,574669824898593973831,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row18Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,574669824898593973831,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row19Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,574669824898593973831,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row20Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,574669824898593973831,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row21Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,574669824898593973831,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row22Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,574669824898593973831,1149339649797187947661) = true := by
  decide +kernel

theorem modularSecondNearHeads154Row23Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,648147725985517666303,891203123142730227457) = true := by
  decide +kernel

theorem modularSecondNearHeads154Checked :
    squareSecondNearHeads154.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads154, List.all_cons, List.all_nil, modularSecondNearHeads154Row0Complete, modularSecondNearHeads154Row1Complete, modularSecondNearHeads154Row2Complete, modularSecondNearHeads154Row3Complete, modularSecondNearHeads154Row4Complete, modularSecondNearHeads154Row5Complete, modularSecondNearHeads154Row6Complete, modularSecondNearHeads154Row7Complete, modularSecondNearHeads154Row8Complete, modularSecondNearHeads154Row9Complete, modularSecondNearHeads154Row10Complete, modularSecondNearHeads154Row11Complete, modularSecondNearHeads154Row12Complete, modularSecondNearHeads154Row13Complete, modularSecondNearHeads154Row14Complete, modularSecondNearHeads154Row15Complete, modularSecondNearHeads154Row16Complete, modularSecondNearHeads154Row17Complete, modularSecondNearHeads154Row18Complete, modularSecondNearHeads154Row19Complete, modularSecondNearHeads154Row20Complete, modularSecondNearHeads154Row21Complete, modularSecondNearHeads154Row22Complete, modularSecondNearHeads154Row23Complete, Bool.and_self]

theorem modularSecondNearHeads155Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (421232720687428272127,648147725985517666303,921302829984080986111) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
