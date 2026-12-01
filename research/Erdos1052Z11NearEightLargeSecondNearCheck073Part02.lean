import Erdos1052Z11NearEightLargeSecondNearCheck073Part00
import Erdos1052Z11NearEightLargeSecondNearCheck073Part01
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

theorem nearEightLargeSecondNearBlock126Head2 :
    ((squareSecondNearHeads126.drop 12).take 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock126Tail :
    (squareSecondNearHeads126.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock126 :
    squareSecondNearHeads126.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondNearBlock126Head0
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeSecondNearBlock126Head1
    (all_of_parent_slice (i := 12) (k := 12) nearEightLargeSecondNearBlock126Head2
    (nearEightLargeSecondNearBlock126Tail)))

theorem nearEightLargeSecondNearBlock127Head0 :
    ((squareSecondNearHeads127.drop 0).take 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock127Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 1534538522631621049663 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 1534538522631621049663 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock127Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 1534538522631621049663 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 1534538522631621049663 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock127Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 1534538522631621049663 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 1534538522631621049663 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock127Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 1534538522631621049663 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock127Head1SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock127Head1SplitS0SplitT1
    (nearEightLargeSecondNearBlock127Head1SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock127Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock127Head1SplitS0Split)

theorem nearEightLargeSecondNearBlock127Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 1684930904856882839551 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 1684930904856882839551 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
