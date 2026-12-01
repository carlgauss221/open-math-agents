import Erdos1052Z11NearEightLargeSecondNearCheck073Part00
import Erdos1052Z11NearEightLargeSecondNearCheck073Part01
import Erdos1052Z11NearEightLargeSecondNearCheck073Part02
import Erdos1052Z11NearEightLargeSecondNearCheck073Part03
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck072
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondNearHeads

namespace OMA.Erdos1052Z11NearEightLargePrefixTraversal

open OMA.Erdos1052Z11NearSquareNumerics
open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareFourthChoices squareFifthChoices squareSixthChoices)
open OMA.Erdos1052Z11NearFifthDenominatorTraversal
open OMA.Erdos1052Z11NearEightLargeWindows (nearEightLargeMayFillGap)
open OMA.Erdos1052Z11NearEightLargeLateTraversal (nearEightLargeAtSixth)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)
open OMA.Erdos1052Z11NearExactTwelveEighthCritical (verified_singleton_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem nearEightLargeSecondNearBlock127Head1SplitS4SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2721148123422585257983 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2721148123422585257983 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock127Head1SplitS4SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2721148123422585257983 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2721148123422585257983 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock127Head1SplitS4SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2721148123422585257983 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2721148123422585257983 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock127Head1SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2721148123422585257983 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock127Head1SplitS4SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock127Head1SplitS4SplitT1
    (nearEightLargeSecondNearBlock127Head1SplitS4SplitTail))

theorem nearEightLargeSecondNearBlock127Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock127Head1SplitS4Split)

theorem nearEightLargeSecondNearBlock127Head1SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock127Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock127Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 342821937246779184127, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock127Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock127Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock127Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock127Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock127Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 8) nearEightLargeSecondNearBlock127Head1SplitS5
    (nearEightLargeSecondNearBlock127Head1SplitTail))))))

theorem nearEightLargeSecondNearBlock127Head1 :
    ((squareSecondNearHeads127.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads127.drop 8).take 1 = [(314422407899058274303, 342821937246779184127, 383634630657928331263)])
    nearEightLargeSecondNearBlock127Head1Split

theorem nearEightLargeSecondNearBlock127Tail :
    (squareSecondNearHeads127.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock127 :
    squareSecondNearHeads127.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeSecondNearBlock127Head0
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondNearBlock127Head1
    (nearEightLargeSecondNearBlock127Tail))

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
