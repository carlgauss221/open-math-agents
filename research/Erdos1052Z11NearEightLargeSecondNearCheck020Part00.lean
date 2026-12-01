import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck019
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

theorem nearEightLargeSecondNearBlock35Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock35Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock35Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock35Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)).drop 9).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock35Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 ([177917354031751407391,314422407899058274303,1994594657339799240703].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock35Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 314422407899058274303, 1994594657339799240703) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock35Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock35Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock35Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock35Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock35Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock35Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock35Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeSecondNearBlock35Head0SplitS7
    (all_of_parent_slice (i := 9) (k := 5) nearEightLargeSecondNearBlock35Head0SplitS8
    (nearEightLargeSecondNearBlock35Head0SplitTail)))))))))

theorem nearEightLargeSecondNearBlock35Head0 :
    ((squareSecondNearHeads35.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads35.drop 0).take 1 = [(177917354031751407391, 314422407899058274303, 1994594657339799240703)])
    nearEightLargeSecondNearBlock35Head0Split

theorem nearEightLargeSecondNearBlock35Tail :
    (squareSecondNearHeads35.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock35 :
    squareSecondNearHeads35.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock35Head0
    (nearEightLargeSecondNearBlock35Tail)

theorem nearEightLargeSecondNearBlock36Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2190080839788595206463 ([177917354031751407391,314422407899058274303,2190080839788595206463].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2190080839788595206463 ([177917354031751407391,314422407899058274303,2190080839788595206463].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
