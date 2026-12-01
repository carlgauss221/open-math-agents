import Erdos1052Z11NearEightLargeSecondNearCheck020Part00
import Erdos1052Z11NearEightLargeSecondNearCheck020Part01
import Erdos1052Z11NearEightLargeSecondNearCheck020Part02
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

theorem nearEightLargeSecondNearBlock36Head1SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock36Head1SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock36Head1SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock36Head1SplitS3SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock36Head1SplitS3SplitT1
    (nearEightLargeSecondNearBlock36Head1SplitS3SplitTail))

theorem nearEightLargeSecondNearBlock36Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock36Head1SplitS3Split)

theorem nearEightLargeSecondNearBlock36Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock36Head1SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock36Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 ([177917354031751407391,314422407899058274303,2721148123422585257983].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock36Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 314422407899058274303, 2721148123422585257983) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock36Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock36Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock36Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock36Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock36Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock36Head1SplitS5
    (nearEightLargeSecondNearBlock36Head1SplitTail))))))

theorem nearEightLargeSecondNearBlock36Head1 :
    ((squareSecondNearHeads36.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads36.drop 1).take 1 = [(177917354031751407391, 314422407899058274303, 2721148123422585257983)])
    nearEightLargeSecondNearBlock36Head1Split

theorem nearEightLargeSecondNearBlock36Tail :
    (squareSecondNearHeads36.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock36 :
    squareSecondNearHeads36.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock36Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock36Head1
    (nearEightLargeSecondNearBlock36Tail))

theorem nearEightLargeSecondNearBlock37Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 6586324892829310687651 (extendProducts ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 6586324892829310687651)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 6586324892829310687651 (extendProducts ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock37Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 6586324892829310687651 (extendProducts ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 6586324892829310687651)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 6586324892829310687651 (extendProducts ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock37Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 6586324892829310687651 (extendProducts ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 6586324892829310687651)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 6586324892829310687651 (extendProducts ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 6586324892829310687651)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock37Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 6586324892829310687651 (extendProducts ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 6586324892829310687651) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock37Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock37Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock37Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock37Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [6586324892829310687651])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock37Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock37Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock37Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 6).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 3011361496229313396223 8439961874473915773151 (extendProducts ([177917354031751407391,314422407899058274303,3011361496229313396223].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
