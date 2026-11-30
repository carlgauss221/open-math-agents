import Erdos1052Z11NearMixedSecondNearCheck110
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

theorem modularSecondNearHeads143Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,383634630657928331263,921302829984080986111) = true := by
  decide +kernel

theorem modularSecondNearHeads143Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,383634630657928331263,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads143Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,383634630657928331263,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads143Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,383634630657928331263,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads143Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,383634630657928331263,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads143Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,383634630657928331263,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads143Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,383634630657928331263,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads143Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,383634630657928331263,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads143Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,383634630657928331263,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads143Row10Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,383634630657928331263,2190080839788595206463) = true := by
  decide +kernel

theorem modularSecondNearHeads143Row11Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (342821937246779184127,421232720687428272127,487300670404803166207) = true := by
  decide +kernel

theorem modularSecondNearHeads143Checked :
    squareSecondNearHeads143.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads143, List.all_cons, List.all_nil, modularSecondNearHeads143Row0Complete, modularSecondNearHeads143Row1Complete, modularSecondNearHeads143Row2Complete, modularSecondNearHeads143Row3Complete, modularSecondNearHeads143Row4Complete, modularSecondNearHeads143Row5Complete, modularSecondNearHeads143Row6Complete, modularSecondNearHeads143Row7Complete, modularSecondNearHeads143Row8Complete, modularSecondNearHeads143Row9Complete, modularSecondNearHeads143Row10Complete, modularSecondNearHeads143Row11Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
