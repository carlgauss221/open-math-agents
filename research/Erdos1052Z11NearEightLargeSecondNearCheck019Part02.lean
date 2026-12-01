import Erdos1052Z11NearEightLargeSecondNearCheck019Part00
import Erdos1052Z11NearEightLargeSecondNearCheck019Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck018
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

theorem nearEightLargeSecondNearBlock34Tail :
    (squareSecondNearHeads34.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock34 :
    squareSecondNearHeads34.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock34Head0
    (nearEightLargeSecondNearBlock34Tail)

theorem nearEightLargeSecondNearBlock35Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock35Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 1).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock35Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 5).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock35Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock35Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock35Head0SplitS0SplitT0
    (all_of_parent_slice (i := 1) (k := 4) nearEightLargeSecondNearBlock35Head0SplitS0SplitT1
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeSecondNearBlock35Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock35Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock35Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock35Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock35Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 9803234355530954362111 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 9803234355530954362111 (extendProducts ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
