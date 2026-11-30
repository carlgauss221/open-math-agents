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

theorem modularSecondNearHeads130Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,342821937246779184127,891203123142730227457) = true := by
  decide +kernel

theorem modularSecondNearHeads130Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,342821937246779184127,921302829984080986111) = true := by
  decide +kernel

theorem modularSecondNearHeads130Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,342821937246779184127,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads130Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,342821937246779184127,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads130Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,342821937246779184127,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads130Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,342821937246779184127,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads130Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,342821937246779184127,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads130Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,342821937246779184127,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads130Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303,342821937246779184127,2190080839788595206463) = true := by
  decide +kernel

theorem modularSecondNearHeads130Checked :
    squareSecondNearHeads130.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads130, List.all_cons, List.all_nil, modularSecondNearHeads130Row0Complete, modularSecondNearHeads130Row1Complete, modularSecondNearHeads130Row2Complete, modularSecondNearHeads130Row3Complete, modularSecondNearHeads130Row4Complete, modularSecondNearHeads130Row5Complete, modularSecondNearHeads130Row6Complete, modularSecondNearHeads130Row7Complete, modularSecondNearHeads130Row8Complete, Bool.and_self]

theorem modularSecondNearHeads131Row0Fourth0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 (nearPrefixProducts 57541523968855453 25364273089539473407 [314422407899058274303,383634630657928331263,421232720687428272127])).drop 0).take 4).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (314422407899058274303,383634630657928331263,421232720687428272127)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
