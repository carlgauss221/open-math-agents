import Erdos1052Z11NearMixedSecondNearCheck112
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

theorem modularSecondNearHeads144Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,421232720687428272127,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads144Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,421232720687428272127,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads144Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,421232720687428272127,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads144Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,421232720687428272127,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads144Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,421232720687428272127,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads144Row10Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,421232720687428272127,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads144Row11Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,421232720687428272127,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads144Checked :
    squareSecondNearHeads144.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads144, List.all_cons, List.all_nil, modularSecondNearHeads144Row0Complete, modularSecondNearHeads144Row1Complete, modularSecondNearHeads144Row2Complete, modularSecondNearHeads144Row3Complete, modularSecondNearHeads144Row4Complete, modularSecondNearHeads144Row5Complete, modularSecondNearHeads144Row6Complete, modularSecondNearHeads144Row7Complete, modularSecondNearHeads144Row8Complete, modularSecondNearHeads144Row9Complete, modularSecondNearHeads144Row10Complete, modularSecondNearHeads144Row11Complete, Bool.and_self]

theorem modularSecondNearHeads145Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,487300670404803166207,574669824898593973831) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,487300670404803166207,648147725985517666303) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,487300670404803166207,891203123142730227457) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,487300670404803166207,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,487300670404803166207,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,487300670404803166207,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,487300670404803166207,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,487300670404803166207,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,487300670404803166207,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,487300670404803166207,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row10Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,574669824898593973831,648147725985517666303) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row11Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,574669824898593973831,921302829984080986111) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row12Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,574669824898593973831,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row13Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,574669824898593973831,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row14Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,574669824898593973831,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row15Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,574669824898593973831,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row16Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,574669824898593973831,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row17Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,574669824898593973831,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads145Row18Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,574669824898593973831,1149339649797187947661) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
